import Dispatch
/-! Agent 04. The concrete Stage 9 switch board for r = 3 and odd n (used for n ≥ 17).

Everything is a function of the length `n` and of ONE repaired list `P`. No property of `P` is assumed here.

A canonical word is `1 0^{z₁} 1^{o₁} … 0^{z_k} 1^{o_k - 1}`. It is written as the ZERO-FIRST run list
`[z₁,o₁,…,z_k,o_k]` (the last ones-run counts the leading 1). `zw n X` moves the leading 1 to the end,
so it is the P17 tag `DD.Blocks.tag` of that canonical stream, i.e. the literal entry of Q and of P.

Occurrence identifiers. Cuts and additions are indexed by (chain, step). Straight and alternative switch edges
are indexed by (switch, side). The board list `boardR` keeps one entry per occurrence. -/
open DD Flux
namespace Board4

/-! ## 1. Words -/
abbrev Z := List Nat

/-- `0^{z₁} 1^{o₁} 0^{z₂} …` -/
def spell : Z → List Bool
  | [] => []
  | [z] => List.replicate z false
  | z::o::s => List.replicate z false ++ List.replicate o true ++ spell s

def zw (n : Nat) (X : Z) : Word n := RunWords.toWord n (spell X)

/-- Clear the last bit of the canonical word. -/
def clr : Z → Z
  | [z,o] => if o ≤ 2 then [z+1,1] else [z,o-2,1,1]
  | z::o::s => z::o::clr s
  | s => s

/-! ## 2. Chains. A step is a cut, written (even end, odd end). -/
structure Chain where
  src : Z
  steps : List (Z × Z)
  sink : Z

/-- the ordinary cut: the last bit of `X` is set -/
def lb (X : Z) : Z × Z := (clr X, X)
def run1 (k : Nat) (f : Nat → Z) : List (Z × Z) := (List.range k).map fun i => lb (f i)
def run2 (k : Nat) (f g : Nat → Z) : List (Z × Z) := (List.range k).flatMap fun i => [lb (f i),lb (g i)]

/-! ### Boundary words next to deleted weights 2 and n-2 -/
def sigma (n : Nat) : Z := [n-3,3]
def xp (n c : Nat) : Z := [n-3-c,2,c,1]
def xm (n c : Nat) : Z := [n-3-c,1,c,2]
/-- `Za(x)` -/
def za (n x : Nat) : Z :=
  if x = 0 then [2,n-4,1,1] else if x % 2 = 0 then [1,x,1,n-4-x,1,1] else [1,n-4-x,1,1,1,x]
/-- the other neighbour: `Zg(x)`, `stray(x)`, or the cube `BBB` when 3x = n-3 -/
def zg (n x : Nat) : Z :=
  if x = 0 then [2,n-5,1,2] else if x % 2 = 1 then [1,n-2-x,1,x-2,1,1] else
  if 3*x+5 ≤ n then [1,x,1,n-5-2*x,1,x+2] else if 3*x+3 = n then [1,x,1,x,1,x] else [1,x-2,1,1,1,n-2-x]

/-! ### The four words of the exceptional repair (n = 3d, x = d-1) -/
def wABA (x : Nat) : Z := [1,x-2,1,1,1,x,1,x-2,1,1]
def wCBA (x : Nat) : Z := [1,x-4,1,1,1,1,1,x,1,x-2,1,1]
def wCAA (x : Nat) : Z := [1,x-4,1,1,1,1,1,x-2,1,1,1,x-2,1,1]
def wCAB (x : Nat) : Z := [1,x-4,1,1,1,1,1,x-2,1,1,1,x]
def wCBB (x : Nat) : Z := [1,x-4,1,1,1,1,1,x,1,x]

/-! ### Chain bodies -/
def m (n : Nat) : Nat := n/2

def s0 (n : Nat) : Chain := ⟨sigma n, run1 (m n-3) (fun t => [n-5-2*t,5+2*t]), za n 0⟩
def s1 (n : Nat) : Chain := ⟨sigma n,
  lb [n-6,3,1,2] :: lb [n-9,3,1,2,1,2] :: run1 (m n-5) (fun t => [n-11-2*t,3,1,2,1,4+2*t]), zg n 2⟩

/-- the only cut that is not a last-bit cut -/
def mHi (n : Nat) : Z := [n-12,2,1,1,3,1,1,3]
def mLo (n : Nat) : Z := [n-12,2,1,1,3,1,2,2]

def t2one (n : Nat) := run1 (m n-3) (fun t => [n-6-2*t,1,1,4+2*t])
def t2ev (n h : Nat) : List (Z × Z) :=
  run1 (m n-2-2*h) (fun t => [n-5-2*h-2*t,1,2*h,4+2*t]) ++
  lb [2*h,n-3-4*h,1,1,2*h-1,2] ::
  run2 (h-1) (fun i => [2*h-1-2*i,2+2*i,1,1,2*h-2-2*i,n-1-4*h+2*i])
    (fun i => [2*h-2-2*i,n-1-4*h+2*i,1,1,2*h-3-2*i,4+2*i])
def t2od (n h : Nat) : List (Z × Z) :=
  lb [n-7-2*h,1,2*h+1,2,1,2] ::
  run1 (m n-4-2*h) (fun t => [n-9-2*h-2*t,1,2*h+1,2,1,4+2*t]) ++
  lb [2*h+1,2,1,n-7-4*h,1,1,2*h-1,2] :: lb [2*h-1,2,1,n-7-4*h,1,1,2*h-1,4] ::
  run2 (h-1) (fun i => [2*h-1-2*i,4+2*i,1,1,2*h-3-2*i,2,1,n-5-4*h+2*i])
    (fun i => [2*h-3-2*i,2,1,n-5-4*h+2*i,1,1,2*h-3-2*i,6+2*i])
/-- `c = m-2` odd, `n = 4q+11` -/
def t2la (q : Nat) : List (Z × Z) :=
  lb [2*q+3,2,2,1,2*q+1,2] :: lb [2*q+1,2,2,1,2*q+1,4] ::
  run2 q (fun i => [2*q+1-2*i,4+2*i,1,1,2*q-1-2*i,2,1,2+2*i])
    (fun i => [2*q-1-2*i,2,1,2+2*i,1,1,2*q-1-2*i,6+2*i])

def t1a (n : Nat) : List (Z × Z) :=
  lb [n-8,1,3,4] :: run1 (m n-6) (fun t => [n-10-2*t,1,3,6+2*t]) ++
  [lb [3,n-9,1,1,2,2], lb [2,2,1,1,1,n-7]]
def t1b (n : Nat) := run1 (m n-3) (fun t => [n-7-2*t,2,2,3+2*t])
def t1c (n : Nat) := lb [n-6,2,1,3] :: run1 (m n-4) (fun t => [n-8-2*t,2,1,5+2*t])
def t1e (n : Nat) : List (Z × Z) :=
  lb [n-12,2,5,1,2,2] :: (mLo n,mHi n) ::
  run1 (m n-7) (fun t => [n-14-2*t,2,1,1,3,1,1,5+2*t]) ++
  [lb [3,1,1,n-12,1,1,1,4], lb [1,4,1,1,1,1,1,n-10]]
/-- `c = 2h+1 ≥ 7` -/
def t1od (n h : Nat) : List (Z × Z) :=
  lb [n-4-2*h,2,2,1,2*h-3,2] ::
  run1 (m n-2*h) (fun t => [n-6-2*h-2*t,2,2,1,2*h-3,4+2*t]) ++
  run2 (h-2) (fun i => [2*h-3-2*i,n+1-4*h+2*i,1,1,2*h-5-2*i,2,1,2+2*i])
    (fun i => [2*h-5-2*i,2,1,2+2*i,1,1,2*h-5-2*i,n+3-4*h+2*i])
/-- `c = 2h ≥ 4`, `3c+5 ≤ n` -/
def t1ev (n h : Nat) : List (Z × Z) :=
  lb [n-3-2*h,2,1,1,2*h-3,2] ::
  run1 (m n-2*h-3) (fun t => [n-5-2*h-2*t,2,1,1,2*h-3,4+2*t]) ++
  lb [2*h+1,2,1,1,2*h-3,n-5-4*h,1,2] ::
  run1 2 (fun t => [2*h-1-2*t,2,1,1,2*h-3,n-5-4*h,1,4+2*t]) ++
  run2 (h-2) (fun i => [2*h-3-2*i,n-5-4*h,1,6+2*i,1,1,2*h-5-2*i,4+2*i])
    (fun i => [2*h-5-2*i,4+2*i,1,1,2*h-5-2*i,n-5-4*h,1,8+2*i])
/-- `c = 2h`, `3c+3 = n`: the last two cuts use the repaired edge ABA–CBA -/
def t1sp (h : Nat) : List (Z × Z) :=
  lb [4*h,2,1,1,2*h-3,2] ::
  run1 (h-1) (fun t => [4*h-2-2*t,2,1,1,2*h-3,4+2*t]) ++
  lb [2*h-1,2,1,1,2*h-3,2*h,1,2] :: lb [2*h-3,2,1,1,2*h-3,2*h,1,4] ::
  run2 (h-3) (fun i => [2*h-3-2*i,2*h,1,4+2*i,1,1,2*h-5-2*i,4+2*i])
    (fun i => [2*h-5-2*i,4+2*i,1,1,2*h-5-2*i,2*h,1,6+2*i]) ++
  [lb [3,2*h,1,2*h-2,1,1,1,2*h-2], (wABA (2*h),wCBA (2*h)), lb [1,2*h-4,1,3,1,2*h,1,2*h]]
/-- `c = 2h ≥ 4`, `3c+1 ≥ n` -/
def t1hi (n h : Nat) : List (Z × Z) :=
  lb [n-3-2*h,2,1,1,2*h-3,2] ::
  run1 (m n-2*h) (fun t => [n-5-2*h-2*t,2,1,1,2*h-3,4+2*t]) ++
  run2 (h-2) (fun i => [2*h-3-2*i,n+1-4*h+2*i,1,1,2*h-4-2*i,4+2*i])
    (fun i => [2*h-4-2*i,4+2*i,1,1,2*h-5-2*i,n+3-4*h+2*i])

/-- the chain of the source `x⁻_c`, `1 ≤ c ≤ m-2` -/
def t2 (n c : Nat) : Chain where
  src := xm n c
  steps := if c = 1 then t2one n else if c % 2 = 0 then t2ev n (c/2) else
    if c = m n-2 then t2la ((n-11)/4) else t2od n (c/2)
  sink := if c = 1 then za n 1 else za n (c+1)
/-- the chain of the source `x⁺_c`, `1 ≤ c ≤ m-1` -/
def t1 (n c : Nat) : Chain where
  src := xp n c
  steps := if c = 1 then t1a n else if c = 2 then t1b n else if c = 3 then t1c n else if c = 5 then t1e n else
    if c % 2 = 1 then t1od n (c/2) else if 3*c+5 ≤ n then t1ev n (c/2) else
    if 3*c+3 = n then t1sp (c/2) else t1hi n (c/2)
  sink := if c = 1 then zg n 5 else if c = 2 then zg n 0 else if c = 3 then za n 2 else
    if c = 5 then zg n 3 else zg n c

/-- All n-2 chains. The source σ occurs twice because its deficit is two. -/
def chains (n : Nat) : List Chain :=
  s0 n :: s1 n :: ((List.range (m n-2)).map (fun i => t2 n (i+1)) ++
    (List.range (m n-1)).map (fun i => t1 n (i+1)))

/-! ## 3. Occurrence lists -/
/-- cuts of a chain, oriented (even, odd) -/
def Chain.cuts (c : Chain) : List (Z × Z) := c.steps
/-- additions of a chain, oriented (even, odd): `previous odd word — next even word` -/
def adds (s : Z) (t : Z) : List (Z × Z) → List (Z × Z)
  | [] => [(t,s)]
  | e::l => (e.1,s) :: adds e.2 t l
def Chain.adds (c : Chain) : List (Z × Z) := Board4.adds c.src c.sink c.steps

def allCuts (n : Nat) : List (Z × Z) := (chains n).flatMap Chain.cuts
def allAdds (n : Nat) : List (Z × Z) := (chains n).flatMap Chain.adds

/-! ## 4. Switches. `(a,b),(c,d)` are the straight edges, `(a,d),(c,b)` the alternatives;
`a,c` have even weight and `b,d` odd weight. -/
structure Sw (α : Type) where
  (a b c d : α)
/-- Λ_c, 2 ≤ c ≤ m-1: straight edges `x11–x01`, `y01–y11` across the deleted word `1 0^{n-2-c} 1 0^c`. -/
def lam (n c : Nat) : Sw Z where
  a := if c = 2 then [n-4,4] else [n-2-c,1,c-2,3]
  b := [n-2-c,1,c-1,2]
  c := [n-3-c,2,c-1,2]
  d := if c = 2 then [n-5,5] else [n-3-c,2,c-2,3]
/-- Σ, with prefix `1 0^{n-9}` -/
def sig (n : Nat) : Sw Z where
  a := [n-9,3,1,5]
  b := [n-9,3,1,2,1,2]
  c := [n-9,3,2,1,1,2]
  d := [n-9,3,2,4]
/-- M, next to the only non-last-bit cut -/
def msw (n : Nat) : Sw Z where
  a := mLo n
  b := [n-12,2,1,1,3,1,3,1]
  c := [n-12,2,1,1,3,1,1,1,1,1]
  d := mHi n
/-- R, only when n = 3(x+1) -/
def rsw (x : Nat) : Sw Z := ⟨wCAA x,wCAB x,wCBB x,wCBA x⟩

def switches (n : Nat) : List (Sw Z) :=
  sig n :: msw n :: ((if n % 3 = 0 then [rsw (n/3-1)] else []) ++
    (List.range (m n-2)).map fun i => lam n (i+2))

def Sw.straight {α} (s : Sw α) : List (α × α) := [(s.a,s.b),(s.c,s.d)]
def Sw.all {α} (s : Sw α) : List (α × α) := [(s.a,s.b),(s.c,s.d),(s.a,s.d),(s.c,s.b)]

/-! ## 5. The board over a repaired list `P` -/
abbrev Arcs (n : Nat) := List (Arc (Word n))
def up (n : Nat) (l : List (Z × Z)) : Arcs n := l.map fun e => (zw n e.1,zw n e.2)

/-- consecutive pairs of a list -/
def pairs {V : Type} : List V → List (V × V)
  | a::b::l => (a,b) :: pairs (b::l)
  | _ => []

section
open Classical
/-- turn an edge so that its even end comes first -/
noncomputable def ori {n : Nat} (e : Word n × Word n) : Word n × Word n :=
  if weight e.1 % 2 = 0 then e else (e.2,e.1)
/-- the path edges with both ends in the band, once each -/
noncomputable def bandEdges {n : Nat} (r : Nat) (P : List (Word n)) : Arcs n :=
  ((pairs P).filter fun e => decide (band r e.1 ∧ band r e.2)).map ori

variable (n : Nat) (P : List (Word n))
def cutArcs : Arcs n := up n (allCuts n)
def addArcs : Arcs n := up n (allAdds n)
def straightArcs : Arcs n := up n ((switches n).flatMap Sw.straight)
def choiceArcs : Arcs n := up n ((switches n).flatMap Sw.all)
/-- path edges that are neither cut nor offered by a switch -/
noncomputable def kept : Arcs n :=
  (bandEdges 3 P).filter fun e => decide (e ∉ cutArcs n ∧ e ∉ straightArcs n)

noncomputable def boardA : List (Word n) := P.filter fun w => decide (band 3 w ∧ weight w % 2 = 0)
noncomputable def boardB : List (Word n) := P.filter fun w => decide (band 3 w ∧ weight w % 2 = 1)
noncomputable def boardR : Arcs n := straightArcs n ++ (kept n P ++ addArcs n)
noncomputable def boardT : Arcs n := choiceArcs n ++ (kept n P ++ addArcs n)

/-- **The board.** `P` is the one repaired list shared by balance (04), trace and connectivity (05). -/
noncomputable def board (hn : 0<n) : Dispatch.BandData hn 3 :=
  ⟨boardA n P,boardB n P,boardR n P,boardT n P⟩
end

/-! ## 6. The shared interface with the exceptional trace (05)
For `3 ∣ n` the words ABA, CBA, BBB, CAA lie in a repair zone, so `Dispatch.Protected` says nothing about
their edges. Balance needs exactly these four edges of the SAME list `P`; nothing about them is assumed silently. -/
/-- neighbours in the list, in either direction -/
def Near {V : Type} (P : List V) (u v : V) : Prop := Link u v P ∨ Link v u P

/-- `n = 3(x+1)` -/
structure ExcTrace (n x : Nat) (P : List (Word n)) : Prop where
  /-- created by the repair; cut by the last chain step -/
  aba_cba : Near P (zw n (wABA x)) (zw n (wCBA x))
  /-- the straight edges of the switch R -/
  caa_cab : Near P (zw n (wCAA x)) (zw n (wCAB x))
  cba_cbb : Near P (zw n (wCBA x)) (zw n (wCBB x))
  /-- the deleted edge at the cube BBB; the other end `1 0 1^x 0 1^{2x}` has weight n-2 -/
  bbb_top : Near P (zw n [1,x,1,x,1,x]) (zw n [1,x,1,2*x+1])
end Board4
