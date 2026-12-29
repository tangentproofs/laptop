// Check in a real browser that an action of the user takes over from a replay
// that is still running: the older action must send nothing more to the kernel
// and must not change what the newer one shows.
//
//   npm run build && AMPHECK_PORT=4799 npm start &      # in ampheck-web/
//   node scripts/replay-race-e2e.mjs http://127.0.0.1:4799/
//
// Playwright is resolved as in tutorial-e2e.mjs (NODE_PATH, PW_CHROME).
import { createRequire } from 'node:module';

const require = createRequire(import.meta.url);
const { chromium } = require('playwright');
const base = process.argv[2] ?? 'http://127.0.0.1:4799/';
const browser = await chromium.launch(process.env.PW_CHROME ? { executablePath: process.env.PW_CHROME } : {});

/** Each request to the kernel takes this long, so an action lands mid-replay. */
const DELAY = 150;
/** Nothing sent for this long, with nothing open, is the end of a scenario. A page
 * redraws a few hundred suggestions between requests, which takes a while. */
const QUIET = 2000;
let failures = 0;

async function scenario(name, run) {
  const page = await browser.newPage();
  page.setDefaultTimeout(20000);
  const sent = [];
  const errors = [];
  let open = 0;
  page.on('pageerror', (e) => errors.push(e.message));
  await page.route('**/api', async (route) => {
    const { op, arg } = route.request().postDataJSON();
    sent.push((arg ? `${op} ${arg}` : op).slice(0, 80));
    open++;
    try {
      await new Promise((r) => setTimeout(r, DELAY));
      await route.fulfill({ response: await route.fetch() });
    } finally {
      open--;
    }
  });
  const t = {
    page, sent,
    /** Choose an example by a piece of its label. */
    pick: (label) => page.evaluate((l) => {
      const b = [...document.querySelectorAll('.examples-panel button')].find((x) => x.textContent.includes(l));
      if (!b) throw new Error(`no example ${l}`);
      b.click();
    }, label),
    click: (label) => page.evaluate((l) => {
      const b = [...document.querySelectorAll('button')].find((x) => x.textContent === l);
      if (!b) throw new Error(`no button ${l}`);
      b.click();
    }, label),
    /** Wait until the page has sent `line`. */
    until: async (line) => {
      for (let i = 0; i < 1000 && !sent.some((s) => s.startsWith(line)); i++) await page.waitForTimeout(10);
      if (!sent.some((s) => s.startsWith(line))) throw new Error(`never sent ${line}`);
    },
    /** Wait until every request is answered and nothing more is sent for a while. */
    settle: async () => {
      for (let n = -1; n !== sent.length || open > 0;) { n = sent.length; await page.waitForTimeout(QUIET); }
    },
    note: () => page.locator('.note-bar').textContent(),
    proof: () => page.locator('.pane.proof .line .formula').allTextContents(),
  };
  try {
    await page.goto(base);
    await page.waitForFunction(() => document.querySelector('.examples-panel .ex-group')
      && document.querySelector('.pane.proof button'));
    await t.click('new');
    await t.settle();
    sent.length = 0;
    const problems = (await run(t)).filter(Boolean);
    problems.push(...errors);
    if (problems.length) throw new Error(problems.join('; '));
    console.log(`PASS ${name}`);
  } catch (e) {
    failures++;
    console.log(`FAIL ${name}: ${e.message}\n     sent: ${JSON.stringify(sent)}`);
  } finally {
    await page.close();
  }
}

const isnt = (ok, what) => (ok ? '' : what);
/** What was sent from the `n`-th line starting with `line` on. */
const from = (sent, line) => sent.slice(sent.findLastIndex((s) => s.startsWith(line)));

const LONG = 'Prove (a⇒b)∨(b⇒a)';   // the longest replay
const OTHER = '(excluded middle)';

await scenario('another example takes over', async (t) => {
  await t.pick(LONG);
  await t.until('cmd apply');
  await t.pick(OTHER);
  await t.settle();
  const after = from(t.sent, 'reset');
  const start = after.filter((s) => s.startsWith('cmd start'));
  return [
    isnt(t.sent.filter((s) => s === 'reset').length === 2, 'expected two resets'),
    isnt(start.length === 1 && !/b\s*⇒\s*a/.test(after.join()), `the older replay went on: ${after}`),
    isnt((await t.note()).includes('every step applied'), `note: ${await t.note()}`),
  ];
});

await scenario('"new" stops a replay', async (t) => {
  await t.pick(LONG);
  await t.until('cmd apply');
  await t.click('new');
  await t.settle();
  return [
    isnt(t.sent.at(-1) === 'reset', `sent after new: ${from(t.sent, 'reset')}`),
    isnt((await t.proof()).length === 0, 'the proof is not empty'),
    isnt(!(await t.note()).includes('every step applied'), `note: ${await t.note()}`),
  ];
});

await scenario('a kernel demo takes over', async (t) => {
  await t.pick(LONG);
  await t.until('cmd apply');
  await t.pick('Portation (kernel demo)');
  await t.pick('Discharge with context');
  await t.until('demo discharge');
  await t.settle();
  return [isnt(t.sent.at(-1) === 'demo discharge', `sent last: ${t.sent.at(-1)}`)];
});

await scenario('undo in a replay stops it', async (t) => {
  await t.pick(LONG);
  await t.until('cmd apply');
  await t.page.waitForFunction(() => [...document.querySelectorAll('button')].some((b) => b.textContent === 'undo (u)' && !b.disabled));
  await t.click('undo (u)');
  await t.until('cmd undo');
  await t.settle();
  return [isnt(t.sent.at(-1) === 'cmd undo', `sent last: ${t.sent.at(-1)}`)];
});

await scenario('loading a file takes over', async (t) => {
  await t.click('new');
  await t.settle();
  const file = await t.page.evaluate(async () => {
    const r = await fetch('api', { method: 'POST', body: JSON.stringify({ op: 'save' }) });
    return (await r.json()).save;
  });
  await t.pick(LONG);
  await t.until('cmd apply');
  await t.page.setInputFiles('#load', { name: 'p.json', mimeType: 'application/json', buffer: Buffer.from(file) });
  await t.until('load');
  await t.settle();
  return [
    isnt(t.sent.at(-1).startsWith('load'), `sent last: ${t.sent.at(-1).slice(0, 40)}`),
    isnt((await t.proof()).length === 0, 'the loaded (empty) proof is not shown'),
  ];
});

await scenario('saving does not stop a replay', async (t) => {
  await t.pick(LONG);
  await t.until('cmd apply');
  await t.click('save');
  await t.settle();
  return [isnt((await t.note()).includes('every step applied'), `note: ${await t.note()}`)];
});

await scenario('a superseded inspection load lets go of the status bar', async (t) => {
  await t.pick('(fail)');
  await t.until('reset');
  await t.click('new');
  await t.settle();
  await t.page.locator('.entry input.expr').first().fill('a ∧');
  await t.click('start');
  await t.settle();
  const note = await t.note();
  return [isnt(!note.includes('FAIL') && !note.includes('examples…'), `the parse error is not shown: ${note}`)];
});

await scenario('an example takes over from a tutorial setup', async (t) => {
  await t.click('tutorial');
  await t.until('reset');
  await t.pick(OTHER);
  await t.settle();
  const after = from(t.sent, 'reset');
  return [
    isnt(after.filter((s) => s.startsWith('cmd start')).length === 1, `sent: ${after}`),
    isnt((await t.note()).includes('every step applied'), `note: ${await t.note()}`),
  ];
});

await browser.close();
console.log(failures === 0 ? 'ALL SCENARIOS PASS' : `${failures} FAILED`);
process.exit(failures === 0 ? 0 : 1);
