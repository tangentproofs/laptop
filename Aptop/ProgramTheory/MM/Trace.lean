import B4.MM

/-!
# Running `mm.b4a` symbolically

What the proof of `mm.b4a` (`Aptop.ProgramTheory.MM.Theory`) needs of the b4
machine, on top of `B4.Theory`:

* the step lemmas for `du sw ov zp lb ls c0 c1 c4 hp`, and for an `rt` that
  halts;
* `codeAt_load`: loading `B4.MM.code` puts each of its bytes at its address;
* `Reaches c P`: the machine, from configuration `c`, runs to one where `P`
  holds;
* `Reaches.trace`: a **trace** - the instructions met from an address on, with
  the way each branch goes - is checked against the assembled bytes by
  evaluation, and leaves the weakest precondition `wp` of the trace to prove.
-/

namespace Aptop.ProgramTheory.MM

open B4

/-! ### Step lemmas -/

theorem dsh_lt {s : State} (hw : WF s) (h : (dstack s).length < STACKSZ) : getDSH s < STACKSZ := by
  rwa [dstack_length s hw] at h

theorem dstack_le {s : State} (hw : WF s) : (dstack s).length ≤ STACKSZ := by
  rw [dstack_length s hw]; exact hw.dsh

/-- An instruction that pushes a constant. -/
theorem step_const (s : State) (op : UInt8) (v : UInt32) (hw : WF s) (hip : 256 ≤ getIP s)
    (hlt : getIP s + 1 < 2 ^ 32) (hop : high s (getIP s) = op) (hr : runOp s op = dpush s v)
    (hfit : (dstack s).length < STACKSZ) :
    WF (step s) ∧ getIP (step s) = getIP s + 1 ∧ dstack (step s) = dstack s ++ [v] ∧
      Same s (step s) :=
  step_next s _ _ hip hlt hop (hr ▸ dpush_same s v hw (dsh_lt hw hfit))

theorem runOp_du (s : State) (xs : List UInt32) (x : UInt32) (hw : WF s)
    (hd : dstack s = xs ++ [x]) : runOp s 0x8C = dpush s x := by
  obtain ⟨hh, -, hv⟩ := take_pred s.ds xs x (getDSH s) (by rw [hw.ds]; exact hw.dsh) hd
  simp [runOp, show 0 < getDSH s by omega, hv]

theorem runOp_ov (s : State) (xs : List UInt32) (x y : UInt32) (hw : WF s)
    (hd : dstack s = xs ++ [x, y]) : runOp s 0x8E = dpush s x := by
  obtain ⟨hh, ht, -⟩ := take_pred s.ds (xs ++ [x]) y (getDSH s) (by rw [hw.ds]; exact hw.dsh)
    (by simpa [dstack] using hd)
  obtain ⟨-, -, hv⟩ := take_pred s.ds xs x (getDSH s - 1)
    (by rw [hw.ds]; have := hw.dsh; omega) ht
  simp only [List.length_append, List.length_singleton] at hh
  simp [runOp, show 1 < getDSH s by omega, show getDSH s - 2 = getDSH s - 1 - 1 by omega, hv]

/-- `sw`: swap the top two items. -/
theorem step_sw (s : State) (xs : List UInt32) (x y : UInt32) (hw : WF s) (hip : 256 ≤ getIP s)
    (hlt : getIP s + 1 < 2 ^ 32) (hop : high s (getIP s) = 0x8D) (hd : dstack s = xs ++ [x, y]) :
    WF (step s) ∧ getIP (step s) = getIP s + 1 ∧ dstack (step s) = xs ++ [y, x] ∧
      Same s (step s) := by
  refine step_next s _ _ hip hlt hop ?_
  have hr : runOp s 0x8D = dpush (dpush (dpop (dpop s).2).2 (dpop s).1) (dpop (dpop s).2).1 := by
    simp [runOp]
  rw [hr]
  obtain ⟨e1, w1, i1, d1, sm1⟩ := dpop_same s (xs ++ [x]) y hw (by simpa using hd)
  obtain ⟨e2, w2, i2, d2, sm2⟩ := dpop_same _ xs x w1 d1
  have hl : xs.length + 2 ≤ STACKSZ := by have := dstack_le hw; rw [hd] at this; simpa using this
  obtain ⟨w3, i3, d3, sm3⟩ := dpush_same _ y w2 (dsh_lt w2 (by rw [d2]; omega))
  obtain ⟨w4, i4, d4, sm4⟩ := dpush_same _ x w3 (dsh_lt w3 (by rw [d3, d2]; simp; omega))
  rw [e1, e2]
  exact ⟨w4, by rw [i4, i3, i2, i1], by rw [d4, d3, d2]; simp,
    sm1.trans (sm2.trans (sm3.trans sm4))⟩

/-- `zp`: drop the top item. -/
theorem step_zp (s : State) (xs : List UInt32) (x : UInt32) (hw : WF s) (hip : 256 ≤ getIP s)
    (hlt : getIP s + 1 < 2 ^ 32) (hop : high s (getIP s) = 0x8F) (hd : dstack s = xs ++ [x]) :
    WF (step s) ∧ getIP (step s) = getIP s + 1 ∧ dstack (step s) = xs ∧ Same s (step s) := by
  refine step_next s _ _ hip hlt hop ?_
  have hr : runOp s 0x8F = (dpop s).2 := by simp [runOp]
  rw [hr]
  exact (dpop_same s xs x hw hd).2

/-- `lb` and `ls`: push a value read from the byte after the instruction, and skip it. -/
theorem step_byte (s : State) (op : UInt8) (v : UInt32) (hw : WF s) (hip : 256 ≤ getIP s)
    (hlt : getIP s + 2 < 2 ^ 32) (hop : high s (getIP s) = op)
    (hr : runOp s op = setIP (dpush s v) (getIP s + 1)) (hfit : (dstack s).length < STACKSZ) :
    WF (step s) ∧ getIP (step s) = getIP s + 2 ∧ dstack (step s) = dstack s ++ [v] ∧
      Same s (step s) := by
  rw [step_of s _ hip hop, hr]
  obtain ⟨w1, -, d1, sm1⟩ := dpush_same s v hw (dsh_lt hw hfit)
  obtain ⟨w2, i2, d2, sm2⟩ := setIP_same _ (getIP s + 1) w1 (by omega)
  obtain ⟨w3, i3, d3, sm3⟩ := setIP_same _ (getIP (setIP (dpush s v) (getIP s + 1)) + 1) w2
    (by rw [i2]; omega)
  exact ⟨w3, by rw [i3, i2], by rw [d3, d2, d1], sm1.trans (sm2.trans sm3)⟩

theorem get!_high (s : State) (a : Nat) (h : 256 ≤ a) : s.mem.get! a = high s a := by
  simp [high, h]

theorem runOp_lb (s : State) (h : 256 ≤ getIP s) : runOp s 0x96 =
    setIP (dpush s (high s (getIP s + 1)).toUInt32) (getIP s + 1) := by
  simp [runOp, get!_high s (getIP s + 1) (by omega)]

theorem runOp_ls (s : State) (h : 256 ≤ getIP s) : runOp s 0x99 =
    setIP (dpush s (fromInt32 (sbyte (high s (getIP s + 1))))) (getIP s + 1) := by
  simp [runOp, sbyte, get!_high s (getIP s + 1) (by omega)]

/-- `hp d`: hop by `d` from this instruction. -/
theorem step_hp (s : State) (hw : WF s) (hip : 256 ≤ getIP s) (hop : high s (getIP s) = 0x9B)
    (ht : 256 ≤ (Int.ofNat (getIP s) + sbyte (high s (getIP s + 1))).toNat)
    (ht' : (Int.ofNat (getIP s) + sbyte (high s (getIP s + 1))).toNat < MAXBYTE) :
    WF (step s) ∧ getIP (step s) = (Int.ofNat (getIP s) + sbyte (high s (getIP s + 1))).toNat ∧
      dstack (step s) = dstack s ∧ Same s (step s) := by
  have hr : runOp s 0x9B =
      setIP s ((Int.ofNat (getIP s) + sbyte (high s (getIP s + 1))).toNat - 1) := by
    rw [← go_eq _ _ ht]
    simp [runOp, B4.hop, sbyte, get!_high s (getIP s + 1) (by omega)]
  rw [step_of s _ hip hop, hr]
  generalize (Int.ofNat (getIP s) + sbyte (high s (getIP s + 1))).toNat = t at *
  unfold MAXBYTE at ht'
  obtain ⟨w1, i1, d1, sm1⟩ := setIP_same s (t - 1) hw (by omega)
  obtain ⟨w2, i2, d2, sm2⟩ := setIP_same _ (getIP (setIP s (t - 1)) + 1) w1 (by rw [i1]; omega)
  exact ⟨w2, by rw [i2, i1]; omega, by rw [d2, d1], sm1.trans sm2⟩

/-- `rt` with `0` on the control stack: the machine halts. -/
theorem step_rt_halt (s : State) (cs : List UInt32) (hw : WF s) (hip : 256 ≤ getIP s)
    (hlt : getIP s + 1 < 2 ^ 32) (hop : high s (getIP s) = 0x9E) (hc : cstack s = cs ++ [0]) :
    WF (step s) ∧ getIP (step s) = getIP s + 1 ∧ dstack (step s) = dstack s ∧
      cstack (step s) = cs ∧ getRST (step s) = 0 ∧ getRDB (step s) = getRDB s ∧
      high (step s) = high s ∧ (step s).ob = s.ob ∧ getClk (step s) = getClk s := by
  obtain ⟨e1, w1, i1, d1, c1, f1⟩ := cpop_frame s cs 0 hw hc
  have hr : runOp s 0x9E = setRST (cpop s).2 0 := by simp [runOp, e1]
  rw [step_of s _ hip hop, hr]
  generalize (cpop s).2 = s1 at *
  have w2 : WF (setRST s1 0) := ⟨by simpa using w1.mem, w1.ds, w1.cs,
    by rw [getDSH_setRST]; exact w1.dsh, by rw [getCSH_setRST]; exact w1.csh⟩
  obtain ⟨w3, i3, d3, c3, f3⟩ := setIP_frame _ (getIP (setRST s1 0) + 1) w2
    (by rw [getIP_setRST, i1]; omega)
  refine ⟨w3, by rw [i3, getIP_setRST, i1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d3, ← d1]; simp [dstack]
  · rw [c3, ← c1]; simp [cstack]
  · rw [f3.st, getRST_setRST _ _ w1.mem]
  · rw [f3.db, getRDB_setRST, f1.db]
  · rw [f3.high, high_setRST, f1.high]
  · rw [f3.ob, ob_setRST, f1.ob]
  · rw [f3.clk, getClk_setRST, f1.clk]

/-! ### The code in memory -/

/-- The last byte `ws` writes at `a`. -/
def lastWrite (ws : List (Nat × UInt8)) (a : Nat) : Option UInt8 :=
  ws.foldl (fun b w => if w.1 = a then some w.2 else b) none

theorem get!_foldl_set! (a : Nat) : ∀ (ws : List (Nat × UInt8)) (m : ByteArray) (b : Option UInt8),
    a < m.size → m.get! a = b.getD (m.get! a) →
    (ws.foldl (fun m w => m.set! w.1 w.2) m).get! a =
      (ws.foldl (fun b w => if w.1 = a then some w.2 else b) b).getD (m.get! a)
  | [], _, _, _, hb => hb
  | (i, v) :: ws, m, b, ha, hb => by
    simp only [List.foldl_cons]
    by_cases hi : i = a
    · subst hi
      have := get!_foldl_set! i ws (m.set! i v) (some v) (by simpa using ha)
        (by simp [get!_set!_self m i v ha])
      rw [this]
      simp only [↓reduceIte]
      have key : ∀ (ws : List (Nat × UInt8)) (c : UInt8), ∃ d,
          ws.foldl (fun b w => if w.1 = i then some w.2 else b) (some c) = some d := by
        intro ws
        induction ws with
        | nil => exact fun c => ⟨c, rfl⟩
        | cons w ws ih => intro c; simp only [List.foldl_cons]; split <;> exact ih _
      obtain ⟨d, hd⟩ := key ws v
      simp [hd]
    · have hne := get!_set!_ne m i a v hi
      have := get!_foldl_set! a ws (m.set! i v) b (by simpa using ha) (by rw [hne]; exact hb)
      rw [this, hne]; simp [hi]

theorem size_foldl_set! : ∀ (ws : List (Nat × UInt8)) (m : ByteArray),
    (ws.foldl (fun m w => m.set! w.1 w.2) m).size = m.size
  | [], _ => rfl
  | _ :: ws, m => by simp only [List.foldl_cons]; rw [size_foldl_set! ws]; simp

theorem load_high (p : Asm.Program) (s : State) {a : Nat} {v : UInt8} (ha : a < s.mem.size)
    (h1 : 256 ≤ a) (hv : lastWrite p.writes a = some v) : high (p.load s) a = v := by
  have hm := get!_foldl_set! a p.writes s.mem none ha (by simp)
  unfold lastWrite at hv
  rw [hv] at hm
  simp only [high, h1, ↓reduceIte]
  exact hm

theorem load_size (p : Asm.Program) (s : State) : (p.load s).mem.size = s.mem.size :=
  size_foldl_set! p.writes s.mem

/-- A program that writes only high memory leaves the registers alone. -/
theorem load_low (p : Asm.Program) (s : State) {a : Nat} (ha : a < 256)
    (hp : p.writes.all (fun w => decide (256 ≤ w.1)) = true) :
    (p.load s).mem.get! a = s.mem.get! a := by
  have key : ∀ (ws : List (Nat × UInt8)) (m : ByteArray),
      ws.all (fun w => decide (256 ≤ w.1)) = true →
      (ws.foldl (fun m w => m.set! w.1 w.2) m).get! a = m.get! a := by
    intro ws
    induction ws with
    | nil => exact fun _ _ => rfl
    | cons w ws ih =>
      intro m hw
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [List.foldl_cons]
      rw [ih _ hw.2, get!_set!_ne _ _ _ _ (by omega)]
  exact key p.writes s.mem hp

/-- The byte of `mm.b4a` at `a`. -/
def codeByte (a : Nat) : UInt8 := (lastWrite MM.code.writes a).getD 0

/-- Where the routines start: after the three variables. -/
scoped notation "CODE" => 268
/-- Where the code ends. -/
scoped notation "END" => 649

/-- The routines of `mm.b4a` are in memory. The variables before them may have
any values. -/
def CodeAt (m : Nat → UInt8) : Prop := ∀ a, CODE ≤ a → a < END → m a = codeByte a

/-- **Loading puts the code in memory**: each byte at its address, and the
variables `0`. -/
theorem codeAt_load (s : State) (h : s.mem.size = MAXBYTE) :
    CodeAt (high (MM.code.load s)) ∧ ∀ a, 256 ≤ a → a < CODE → high (MM.code.load s) a = 0 := by
  have hc : ∀ i : Fin 393, (lastWrite MM.code.writes (256 + i.1)).isSome = true := by
    decide +kernel
  have hz : ∀ i : Fin 12, codeByte (256 + i.1) = 0 := by decide +kernel
  have hb : ∀ a, 256 ≤ a → a < END → high (MM.code.load s) a = codeByte a := by
    intro a h1 h2
    have hs := hc ⟨a - 256, by omega⟩
    simp only [show 256 + (a - 256) = a by omega] at hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    rw [load_high MM.code s (by rw [h]; unfold MAXBYTE; omega) h1 hv, codeByte, hv]
    rfl
  refine ⟨fun a h1 h2 => hb a (by omega) h2, fun a h1 h2 => ?_⟩
  rw [hb a h1 (by omega)]
  have := hz ⟨a - 256, by omega⟩
  simpa only [show 256 + (a - 256) = a by omega] using this

theorem CodeAt.writeWord {m : Nat → UInt8} (h : CodeAt m) {a : Nat} (v : UInt32)
    (ha : a + 4 ≤ CODE ∨ END ≤ a) : CodeAt (writeWord m a v) := by
  intro i h1 h2
  rw [← h i h1 h2]
  unfold B4.writeWord
  simp [show i ≠ a by omega, show i ≠ a + 1 by omega, show i ≠ a + 2 by omega,
    show i ≠ a + 3 by omega]

/-! ### Configurations -/

/-- What the proof follows of a state. The stacks are top first. -/
structure Cfg where
  /-- The instruction pointer. -/
  ip : Nat
  /-- The data stack, top first. -/
  ds : List UInt32
  /-- The control stack, top first. -/
  cs : List UInt32
  /-- The memory above the registers. -/
  m : Nat → UInt8
  /-- Whether the machine is running. -/
  on : Bool := true

/-- The state `s` is in configuration `c`. -/
structure At (s : State) (c : Cfg) : Prop where
  wf : WF s
  ip : getIP s = c.ip
  ds : dstack s = c.ds.reverse
  cs : cstack s = c.cs.reverse
  m : high s = c.m
  st : getRST s = if c.on then 1 else 0
  db : getRDB s = 0

theorem At.running {s : State} {c : Cfg} (h : At s c) (hc : c.on = true) : Running s :=
  ⟨by simp [h.st, hc], h.db⟩

theorem runN_add (a b : Nat) (s : State) : runN (a + b) s = runN b (runN a s) := by
  induction a generalizing s with
  | zero => simp [runN]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    by_cases h : (getRST s == 1 && getRDB s == 0) = true
    · simp only [runN, h, ↓reduceIte]; exact ih _
    · simp only [runN, h]
      cases b with
      | zero => rfl
      | succ b => simp [runN, h]

/-- **The machine, from `c`, runs to a configuration where `P` holds**, with no
output, and the clock register as it was. -/
structure Reaches (c : Cfg) (P : Cfg → Prop) : Prop where
  /-- From any state in `c`. -/
  run : ∀ s, At s c → ∃ k c', P c' ∧ At (runN k s) c' ∧ (runN k s).ob = s.ob ∧
    getClk (runN k s) = getClk s

theorem Reaches.done {c : Cfg} {P : Cfg → Prop} (h : P c) : Reaches c P :=
  ⟨fun _ hs => ⟨0, c, h, hs, rfl, rfl⟩⟩

theorem Reaches.bind {c : Cfg} {P Q : Cfg → Prop} (h : Reaches c P)
    (hq : ∀ c', P c' → Reaches c' Q) : Reaches c Q := by
  refine ⟨fun s hs => ?_⟩
  obtain ⟨k, c', hp, h', o, t⟩ := h.run s hs
  obtain ⟨k', c'', hp', h'', o', t'⟩ := (hq c' hp).run _ h'
  exact ⟨k + k', c'', hp', by rw [runN_add]; exact h'', by rw [runN_add, o', o],
    by rw [runN_add, t', t]⟩

theorem Reaches.mono {c : Cfg} {P Q : Cfg → Prop} (h : Reaches c P) (hq : ∀ c', P c' → Q c') :
    Reaches c Q := h.bind fun c' hc => .done (hq c' hc)

/-! ### Traces -/

/-- A word, from a natural number. -/
def W (n : Nat) : UInt32 := UInt32.ofNat n

/-- A b4 binary. -/
def B (b : Bool) : UInt32 := if b then 0xFFFFFFFF else 0

/-- A step of a trace: an instruction, with the way it goes if it branches. -/
inductive I where
  | c0 | c1 | c4 | lb (n : Nat) | ls (v : UInt32) | li (n : Nat)
  | ad | sb | an | eq | lt | nt
  | du | sw | ov | zp | ri | wi
  /-- `h0`, taken, to `a`. -/
  | bz (a : Nat)
  /-- `h0`, not taken. -/
  | bnz
  /-- `hp` to `a`. -/
  | hp (a : Nat)
  /-- `cl a`, that returns to `r`. -/
  | cl (a r : Nat)
  /-- `rt`, to a known address. -/
  | rt (a : Nat)

/-- The address after a step of a trace. -/
def I.next (ip : Nat) : I → Nat
  | .lb _ | .ls _ | .bnz => ip + 2
  | .li _ => ip + 5
  | .bz a | .hp a | .cl a _ | .rt a => a
  | _ => ip + 1

/-- The word in the code at `a`. -/
def codeWord (a : Nat) : UInt32 := word codeByte a

/-- Where a hop at `ip` lands. -/
def hopTo (ip : Nat) : Nat := (Int.ofNat ip + sbyte (codeByte (ip + 1))).toNat

/-- Whether a step of a trace is the instruction in the code. -/
def I.ok (ip : Nat) : I → Bool
  | .c0 => codeByte ip == 0xC0
  | .c1 => codeByte ip == 0xC1
  | .c4 => codeByte ip == 0xF8
  | .lb n => codeByte ip == 0x96 && (codeByte (ip + 1)).toUInt32 == W n
  | .ls v => codeByte ip == 0x99 && fromInt32 (sbyte (codeByte (ip + 1))) == v
  | .li n => codeByte ip == 0x97 && codeWord (ip + 1) == W n
  | .ad => codeByte ip == 0x80
  | .sb => codeByte ip == 0x81
  | .an => codeByte ip == 0x86
  | .eq => codeByte ip == 0x8A
  | .lt => codeByte ip == 0x8B
  | .nt => codeByte ip == 0x89
  | .du => codeByte ip == 0x8C
  | .sw => codeByte ip == 0x8D
  | .ov => codeByte ip == 0x8E
  | .zp => codeByte ip == 0x8F
  | .ri => codeByte ip == 0x93
  | .wi => codeByte ip == 0x95
  | .bz a => codeByte ip == 0x9C && hopTo ip == a && CODE ≤ a && a < END
  | .bnz => codeByte ip == 0x9C && CODE ≤ hopTo ip && hopTo ip < END
  | .hp a => codeByte ip == 0x9B && hopTo ip == a && CODE ≤ a && a < END
  | .cl a r => codeByte ip == 0x9D && (codeWord (ip + 1)).toNat == a && CODE ≤ a && ip + 5 == r
  | .rt _ => codeByte ip == 0x9E

/-- **A trace is in the code**: from `ip`, its instructions are the ones there,
and it ends at `e`. -/
def follows (e : Nat) : Nat → List I → Bool
  | ip, [] => ip == e
  | ip, i :: is => CODE ≤ ip && ip < END && i.ok ip &&
      follows e (i.next ip) is

/-- A condition on the stacks and the memory. -/
abbrev Post := List UInt32 → List UInt32 → (Nat → UInt8) → Prop

/-- Push `v`, if it fits. -/
def push (v : UInt32) (Q : Post) : Post := fun ds cs m => ds.length < 256 ∧ Q (v :: ds) cs m

/-- **The weakest precondition of a step**: that it can be done, and what it
gives satisfies `Q`. -/
def I.wp (Q : Post) : I → Post
  | .c0 => push (W 0) Q
  | .c1 => push (W 1) Q
  | .c4 => push (W 4) Q
  | .lb n => push (W n) Q
  | .ls v => push v Q
  | .li n => push (W n) Q
  | .ad => fun ds cs m => match ds with | y :: x :: ds => Q ((x + y) :: ds) cs m | _ => False
  | .sb => fun ds cs m => match ds with | y :: x :: ds => Q ((x - y) :: ds) cs m | _ => False
  | .an => fun ds cs m => match ds with | y :: x :: ds => Q ((x &&& y) :: ds) cs m | _ => False
  | .eq => fun ds cs m => match ds with | y :: x :: ds => Q (B (x == y) :: ds) cs m | _ => False
  | .lt => fun ds cs m => match ds with
    | y :: x :: ds => Q (B (decide (toInt32 x < toInt32 y)) :: ds) cs m | _ => False
  | .nt => fun ds cs m => match ds with | x :: ds => Q ((x ^^^ 0xFFFFFFFF) :: ds) cs m | _ => False
  | .du => fun ds cs m => match ds with | x :: ds => push x Q (x :: ds) cs m | _ => False
  | .sw => fun ds cs m => match ds with | y :: x :: ds => Q (x :: y :: ds) cs m | _ => False
  | .ov => fun ds cs m => match ds with | y :: x :: ds => push x Q (y :: x :: ds) cs m | _ => False
  | .zp => fun ds cs m => match ds with | _ :: ds => Q ds cs m | _ => False
  | .ri => fun ds cs m => match ds with
    | a :: ds => (256 ≤ a.toNat ∧ a.toNat + 4 ≤ 65536) ∧ Q (word m a.toNat :: ds) cs m
    | _ => False
  | .wi => fun ds cs m => match ds with
    | a :: v :: ds => (256 ≤ a.toNat ∧ (a.toNat + 4 ≤ CODE ∨ END ≤ a.toNat) ∧
        a.toNat + 4 ≤ 65536) ∧ Q ds cs (writeWord m a.toNat v)
    | _ => False
  | .bz _ => fun ds cs m => match ds with | v :: ds => v = 0 ∧ Q ds cs m | _ => False
  | .bnz => fun ds cs m => match ds with | v :: ds => v ≠ 0 ∧ Q ds cs m | _ => False
  | .hp _ => Q
  | .cl _ r => fun ds cs m => cs.length < 256 ∧ Q ds (W r :: cs) m
  | .rt a => fun ds cs m => match cs with | r :: cs => (r = W a) ∧ Q ds cs m | _ => False

/-- The weakest precondition of a trace. -/
def wp (Q : Post) : List I → Post
  | [] => Q
  | i :: is => i.wp (wp Q is)

/-- The code after an address, read from memory. -/
theorem CodeAt.word {m : Nat → UInt8} (h : CodeAt m) {a : Nat} (h1 : CODE ≤ a) (h2 : a + 4 ≤ END) :
    word m a = codeWord a := by
  unfold codeWord B4.word
  rw [h a h1 (by omega), h (a + 1) (by omega) (by omega), h (a + 2) (by omega) (by omega),
    h (a + 3) (by omega) (by omega)]

/-- What a step lemma gives, for a step that keeps the control stack and the memory. -/
theorem At.of_same {s : State} {c : Cfg} (h : At s c) {ip : Nat} {ds : List UInt32}
    (hs : WF (B4.step s) ∧ getIP (B4.step s) = ip ∧ dstack (B4.step s) = ds.reverse ∧
      Same s (B4.step s)) :
    At (B4.step s) { c with ip := ip, ds := ds } ∧ (B4.step s).ob = s.ob ∧
      getClk (B4.step s) = getClk s := by
  obtain ⟨w, i, d, sm⟩ := hs
  exact ⟨⟨w, i, d, by rw [sm.cs, h.cs], by rw [sm.high, h.m], by rw [sm.st, h.st],
    by rw [sm.db, h.db]⟩, sm.ob, sm.clk⟩

theorem At.of_same' {s : State} {c : Cfg} (h : At s c) {ip : Nat} {ds : List UInt32}
    {xs : List UInt32} (hs : WF (B4.step s) ∧ getIP (B4.step s) = ip ∧ dstack (B4.step s) = xs ∧
      Same s (B4.step s)) (hx : xs = ds.reverse) :
    At (B4.step s) { c with ip := ip, ds := ds } ∧ (B4.step s).ob = s.ob ∧
      getClk (B4.step s) = getClk s := h.of_same (hx ▸ hs)

/-- An instruction that pushes. -/
theorem step_push {s : State} {ip : Nat} {ds cs : List UInt32} {m : Nat → UInt8} {v : UInt32}
    {Q : Post} {n : Nat} (hs : At s ⟨ip, ds, cs, m, true⟩) (hq : push v Q ds cs m) (hm : CodeAt m)
    (hr : (dstack s).length < STACKSZ → WF (B4.step s) ∧ getIP (B4.step s) = n ∧
      dstack (B4.step s) = dstack s ++ [v] ∧ Same s (B4.step s)) :
    ∃ ds' cs' m', Q ds' cs' m' ∧ CodeAt m' ∧ At (B4.step s) ⟨n, ds', cs', m', true⟩ ∧
      (B4.step s).ob = s.ob ∧ getClk (B4.step s) = getClk s :=
  ⟨_, _, _, hq.2, hm, hs.of_same' (hr (by rw [hs.ds]; simpa [STACKSZ] using hq.1))
    (by rw [hs.ds]; simp)⟩

/-- An instruction that takes two items and gives one. -/
theorem step_two {s : State} {ip : Nat} {ds cs : List UInt32} {m : Nat → UInt8} {op : UInt8}
    {x y : UInt32} {Q : Post} (f : UInt32 → UInt32 → UInt32)
    (hs : At s ⟨ip, y :: x :: ds, cs, m, true⟩) (h1 : 256 ≤ ip) (h2 : ip < END)
    (hop : high s (getIP s) = op) (hq : Q (f x y :: ds) cs m) (hm : CodeAt m)
    (hr : ∀ s, runOp s op = (let (y, s) := dpop s; let (x, s) := dpop s; dpush s (f x y))) :
    ∃ ds' cs' m', Q ds' cs' m' ∧ CodeAt m' ∧ At (B4.step s) ⟨ip + 1, ds', cs', m', true⟩ ∧
      (B4.step s).ob = s.ob ∧ getClk (B4.step s) = getClk s := by
  have hip : getIP s = ip := hs.ip
  have h := step_binop' s op f ds.reverse x y hs.wf (by omega) (by omega) hop
    (by rw [hs.ds]; simp) hr
  rw [hip] at h
  exact ⟨_, _, _, hq, hm, hs.of_same' h (by simp)⟩

theorem add_eq (x y : UInt32) : fromInt32 (toInt32 x + toInt32 y) = x + y := by
  apply UInt32.toNat_inj.mp
  have hx := x.toNat_lt; have hy := y.toNat_lt
  simp only [fromInt32, toInt32, UInt32.toNat_ofNat', UInt32.toNat_add]
  split <;> split <;> omega

theorem sub_eq (x y : UInt32) : fromInt32 (toInt32 x - toInt32 y) = x - y := by
  apply UInt32.toNat_inj.mp
  have hx := x.toNat_lt; have hy := y.toNat_lt
  simp only [fromInt32, toInt32, UInt32.toNat_ofNat', UInt32.toNat_sub]
  split <;> split <;> omega

/-- **A step of a trace is a step of the machine.** -/
theorem step_sound {i : I} {ip : Nat} {Q : Post} {ds cs : List UInt32} {m : Nat → UInt8} {s : State}
    (h1 : CODE ≤ ip) (h2 : ip < END) (hi : i.ok ip = true) (hn : i.next ip ≤ END)
    (hn' : CODE ≤ i.next ip)
    (hs : At s ⟨ip, ds, cs, m, true⟩) (hm : CodeAt m) (hq : i.wp Q ds cs m) :
    ∃ ds' cs' m', Q ds' cs' m' ∧ CodeAt m' ∧ At (B4.step s) ⟨i.next ip, ds', cs', m', true⟩ ∧
      (B4.step s).ob = s.ob ∧ getClk (B4.step s) = getClk s := by
  have hip : getIP s = ip := hs.ip
  have hw := hs.wf
  have hhi : high s = m := hs.m
  have hb : high s (getIP s) = codeByte ip := by rw [hip, hhi]; exact hm ip h1 h2
  have hb1 : ip + 1 < END → high s (getIP s + 1) = codeByte (ip + 1) := fun h => by
    rw [hip, hhi]; exact hm _ (by omega) h
  have g1 : 256 ≤ getIP s := by omega
  have g2 : getIP s + 1 < 2 ^ 32 := by omega
  have g3 : getIP s + 5 < MAXBYTE := by unfold MAXBYTE; omega
  cases i
  case c0 | c1 | c4 =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    exact step_push hs hq hm fun hf => by
      have := step_const s _ _ hw g1 g2 hb (by simp [runOp]; rfl) hf
      rwa [hip] at this
  case lb n =>
    simp only [I.ok, Bool.and_eq_true, beq_iff_eq] at hi
    rw [hi.1] at hb
    simp only [I.next] at hn
    exact step_push hs hq hm fun hf => by
      have := step_byte s _ _ hw g1 (by omega) hb (runOp_lb s g1) hf
      rwa [hb1 (by omega), hi.2, hip] at this
  case ls v =>
    simp only [I.ok, Bool.and_eq_true, beq_iff_eq] at hi
    rw [hi.1] at hb
    simp only [I.next] at hn
    exact step_push hs hq hm fun hf => by
      have := step_byte s _ _ hw g1 (by omega) hb (runOp_ls s g1) hf
      rwa [hb1 (by omega), hi.2, hip] at this
  case li n =>
    simp only [I.ok, Bool.and_eq_true, beq_iff_eq] at hi
    rw [hi.1] at hb
    simp only [I.next] at hn
    exact step_push hs hq hm fun hf => by
      have := step_li s _ hw g1 g3 hb rfl hf
      rwa [hip, hhi, hm.word (by omega) (by omega), hi.2] at this
  case ad | sb | an | eq | lt =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    match ds, hs, hq with
    | y :: x :: ds, hs, hq =>
      first
      | exact step_two (fun x y => x + y) hs (by omega) h2 hb hq hm
          (fun s => by rw [runOp_ad]; simp only [add_eq])
      | exact step_two (fun x y => x - y) hs (by omega) h2 hb hq hm
          (fun s => by rw [runOp_sb]; simp only [sub_eq])
      | exact step_two (fun x y => x &&& y) hs (by omega) h2 hb hq hm runOp_an
      | exact step_two (fun x y => B (x == y)) hs (by omega) h2 hb hq hm runOp_eq
      | exact step_two (fun x y => B (decide (toInt32 x < toInt32 y))) hs (by omega) h2 hb hq hm
          (fun s => by rw [runOp_lt]; simp only [B, decide_eq_true_eq])
  case nt =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    match ds, hs, hq with
    | x :: ds, hs, hq =>
      have := step_nt s ds.reverse x hw g1 g2 hb (by rw [hs.ds]; simp)
      rw [hip] at this
      exact ⟨_, _, _, hq, hm, hs.of_same' this (by simp)⟩
  case du =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    match ds, hs, hq with
    | x :: ds, hs, hq =>
      exact step_push hs hq hm fun hf => by
        have := step_const s _ _ hw g1 g2 hb
          (runOp_du s ds.reverse x hw (by rw [hs.ds]; simp)) hf
        rwa [hip] at this
  case ov =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    match ds, hs, hq with
    | y :: x :: ds, hs, hq =>
      exact step_push hs hq hm fun hf => by
        have := step_const s _ _ hw g1 g2 hb
          (runOp_ov s ds.reverse x y hw (by rw [hs.ds]; simp)) hf
        rwa [hip] at this
  case sw =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    match ds, hs, hq with
    | y :: x :: ds, hs, hq =>
      have := step_sw s ds.reverse x y hw g1 g2 hb (by rw [hs.ds]; simp)
      rw [hip] at this
      exact ⟨_, _, _, hq, hm, hs.of_same' this (by simp)⟩
  case zp =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    match ds, hs, hq with
    | x :: ds, hs, hq =>
      have := step_zp s ds.reverse x hw g1 g2 hb (by rw [hs.ds]; simp)
      rw [hip] at this
      exact ⟨_, _, _, hq, hm, hs.of_same' this rfl⟩
  case ri =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    match ds, hs, hq with
    | a :: ds, hs, hq =>
      have := step_ri s ds.reverse a hw g1 g2 hb (by rw [hs.ds]; simp) hq.1.1
        (by have := hq.1.2; unfold MAXBYTE; omega)
      rw [hip, hhi] at this
      exact ⟨_, _, _, hq.2, hm, hs.of_same' this (by simp)⟩
  case wi =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    match ds, hs, hq with
    | a :: v :: ds, hs, hq =>
      obtain ⟨⟨q1, q2, q3⟩, hq⟩ := hq
      have hd : dstack s = ds.reverse ++ [v, a] := by rw [hs.ds]; simp
      obtain ⟨w, i, d, c, r, b, hh, o⟩ := step_wi s ds.reverse v a hw g1 g2 hb hd q1
        (by unfold MAXBYTE; omega)
      exact ⟨_, _, _, hq, hm.writeWord v q2,
        ⟨w, by rw [i, hip]; rfl, d, by rw [c, hs.cs], by rw [hh, hhi], by rw [r, hs.st],
          by rw [b, hs.db]⟩, o, step_wi_clk s ds.reverse v a hw g1 hb hd q1⟩
  case bz a =>
    simp only [I.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hi, hh⟩, ha⟩, ha'⟩ := hi
    rw [hi] at hb
    by_cases hlast : ip + 1 < END
    · have hx : (Int.ofNat (getIP s) + sbyte (high s (getIP s + 1))).toNat = a := by
        rw [hb1 hlast, hip]; exact hh
      match ds, hs, hq with
      | v :: ds, hs, hq =>
        have := step_h0 s ds.reverse v hw g1 (by omega) hb (by rw [hs.ds]; simp)
          (by rw [hx]; omega) (by rw [hx]; unfold MAXBYTE; omega)
        rw [hx, ite_eq_left hq.1] at this
        exact ⟨_, _, _, hq.2, hm, hs.of_same' this rfl⟩
    · have : ip = 648 := by omega
      subst this; exact absurd hi (by decide +kernel)
  case bnz =>
    simp only [I.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    obtain ⟨⟨hi, ha⟩, ha'⟩ := hi
    rw [hi] at hb
    simp only [I.next] at hn
    have hx : (Int.ofNat (getIP s) + sbyte (high s (getIP s + 1))).toNat = hopTo ip := by
      rw [hb1 (by omega), hip]; rfl
    match ds, hs, hq with
    | v :: ds, hs, hq =>
      have := step_h0 s ds.reverse v hw g1 (by omega) hb (by rw [hs.ds]; simp)
        (by rw [hx]; omega) (by rw [hx]; unfold MAXBYTE; omega)
      rw [ite_eq_right hq.1, hip] at this
      exact ⟨_, _, _, hq.2, hm, hs.of_same' this rfl⟩
  case hp a =>
    simp only [I.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hi, hh⟩, ha⟩, ha'⟩ := hi
    rw [hi] at hb
    by_cases hlast : ip + 1 < END
    · have hx : (Int.ofNat (getIP s) + sbyte (high s (getIP s + 1))).toNat = a := by
        rw [hb1 hlast, hip]; exact hh
      have := step_hp s hw g1 hb (by rw [hx]; omega) (by rw [hx]; unfold MAXBYTE; omega)
      rw [hx] at this
      exact ⟨_, _, _, hq, hm, hs.of_same' this hs.ds⟩
    · have : ip = 648 := by omega
      subst this; exact absurd hi (by decide +kernel)
  case cl a r =>
    simp only [I.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hi, hh⟩, ha⟩, ha'⟩ := hi
    rw [hi] at hb
    by_cases hlast : ip + 5 ≤ END
    · have hx : word (high s) (getIP s + 1) = codeWord (ip + 1) := by
        rw [hip, hhi]; exact hm.word (by omega) (by omega)
      obtain ⟨w, i, d, c, f⟩ := step_cl s hw g1 g3 hb (by rw [hx]; omega)
        (by rw [hs.cs]; simpa [STACKSZ] using hq.1)
      refine ⟨_, _, _, hq.2, hm, ⟨w, by rw [i, hx, hh]; rfl, by rw [d, hs.ds], ?_,
        by rw [f.high, hhi], by rw [f.st, hs.st], by rw [f.db, hs.db]⟩, f.ob, f.clk⟩
      rw [c, hs.cs, hip, ha']; simp [Nat.toUInt32, W]
    · have h : ∀ k : Fin 4, codeByte (645 + k.1) ≠ 0x9D := by decide +kernel
      exact absurd hi (by simpa [show 645 + (ip - 645) = ip by omega] using h ⟨ip - 645, by omega⟩)
  case rt a =>
    simp only [I.ok, beq_iff_eq] at hi
    rw [hi] at hb
    simp only [I.next] at hn hn'
    match cs, hs, hq with
    | r :: cs, hs, hq =>
      obtain ⟨hr, hq⟩ := hq
      subst hr
      have ha : (W a).toNat = a := by simp [W]; omega
      obtain ⟨w, i, d, c, f⟩ := step_rt s cs.reverse (W a) hw g1 hb (by rw [hs.cs]; simp)
        (by rw [ha]; omega)
      exact ⟨_, _, _, hq, hm, ⟨w, by rw [i, ha]; rfl, by rw [d, hs.ds], c,
        by rw [f.high, hhi], by rw [f.st, hs.st], by rw [f.db, hs.db]⟩, f.ob, f.clk⟩

theorem follows_start {e : Nat} (he : CODE ≤ e ∧ e ≤ END) : ∀ {is : List I} {ip : Nat},
    follows e ip is = true → CODE ≤ ip ∧ ip ≤ END
  | [], ip, h => by simp only [follows, beq_iff_eq] at h; omega
  | i :: is, ip, h => by
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- **Run a trace**: if it is in the code, and its weakest precondition for
reaching `P` from its end holds, the machine reaches `P` from its start. -/
theorem Reaches.trace {P : Cfg → Prop} (e : Nat) (is : List I) {ip : Nat} {ds cs : List UInt32}
    {m : Nat → UInt8} (hf : follows e ip is = true) (he : CODE ≤ e ∧ e ≤ END) (hm : CodeAt m)
    (h : wp (fun ds cs m => CodeAt m → Reaches ⟨e, ds, cs, m, true⟩ P) is ds cs m) :
    Reaches ⟨ip, ds, cs, m, true⟩ P := by
  induction is generalizing ip ds cs m with
  | nil =>
    simp only [follows, beq_iff_eq] at hf
    subst hf; exact h hm
  | cons i is ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
    have hn := follows_start he h4
    refine ⟨fun s hs => ?_⟩
    obtain ⟨ds', cs', m', hq, hm', hs', o, t⟩ := step_sound h1 h2 h3 hn.2 hn.1 hs hm h
    obtain ⟨k, c', hp, h', o', t'⟩ := (ih h4 hm' hq).run _ hs'
    exact ⟨k + 1, c', hp, by rw [runN_succ_of_running _ _ (hs.running rfl)]; exact h',
      by rw [runN_succ_of_running _ _ (hs.running rfl), o', o],
      by rw [runN_succ_of_running _ _ (hs.running rfl), t', t]⟩

/-- **Back from a call to `r`**: at `r` and running, or, called with `0` for `r`
as `B4.MM.call` does, halted. -/
def Back (r : UInt32) (c : Cfg) : Prop := (r ≠ 0 → c.ip = r.toNat) ∧ c.on = (r != 0)

/-- The last `rt` of a routine. -/
theorem Reaches.ret {P : Cfg → Prop} {ip : Nat} {ds cs : List UInt32} {m : Nat → UInt8}
    {r : UInt32} (hi : I.ok ip (.rt 0) = true) (h1 : CODE ≤ ip) (h2 : ip < END) (hm : CodeAt m)
    (hr : r = 0 ∨ 256 ≤ r.toNat) (h : ∀ c, c.ds = ds → c.cs = cs → c.m = m → Back r c → P c) :
    Reaches ⟨ip, ds, r :: cs, m, true⟩ P := by
  refine ⟨fun s hs => ?_⟩
  have hip : getIP s = ip := hs.ip
  have hhi : high s = m := hs.m
  simp only [I.ok, beq_iff_eq] at hi
  have hb : high s (getIP s) = 0x9E := by rw [hip, hhi, hm ip h1 h2, hi]
  have hcs : cstack s = cs.reverse ++ [r] := by rw [hs.cs]; simp
  have run1 : runN 1 s = B4.step s := by
    rw [show 1 = 0 + 1 from rfl, runN_succ_of_running _ _ (hs.running rfl)]; rfl
  by_cases h0 : r = 0
  · subst h0
    obtain ⟨w, i, d, c, r, b, hh, o, t⟩ := step_rt_halt s cs.reverse hs.wf (by omega) (by omega)
      hb hcs
    refine ⟨1, ⟨ip + 1, ds, cs, m, false⟩, h _ rfl rfl rfl ⟨by simp, by simp⟩, ?_⟩
    rw [run1]
    exact ⟨⟨w, by rw [i, hip], by rw [d, hs.ds], c, by rw [hh, hhi], by simp [r],
      by rw [b, hs.db]⟩, o, t⟩
  · obtain ⟨w, i, d, c, f⟩ := step_rt s cs.reverse r hs.wf (by omega) hb hcs
      (hr.resolve_left h0)
    refine ⟨1, ⟨r.toNat, ds, cs, m, true⟩, h _ rfl rfl rfl ⟨fun _ => rfl, by simp [h0]⟩, ?_⟩
    rw [run1]
    exact ⟨⟨w, i, by rw [d, hs.ds], c, by rw [f.high, hhi], by rw [f.st, hs.st],
      by rw [f.db, hs.db]⟩, f.ob, f.clk⟩

end Aptop.ProgramTheory.MM
