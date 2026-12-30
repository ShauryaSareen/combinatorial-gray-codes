import Check
/-!
Certificate format for two-flip cyclic orders. The final target is a raw
word, while all intervening vertices are specified as rotation classes.
-/
open DD
namespace SmallTwo
variable {n r : Nat} {hn : 0<n}

def Jump (hn : 0<n) (x y : Word n) :=
  hamming hn x y = 1 ∨ hamming hn x y = 2

inductive Follow (hn : 0<n) : Word n → List (Word n) → Word n → Prop
  | last {x y} : Jump hn x y → Follow hn x [] y
  | add {x p u y L} : Jump hn x p → rep hn p = rep hn u →
      Follow hn p L y → Follow hn x (u::L) y

def Order (hn : 0<n) (r : Nat) :=
  ∃ x L, 3≤(x::L).length ∧ Spans hn r (x::L) ∧
    ∀ t, t<n → Follow hn x L (rot hn x t)

def ok (hn : 0<n) (x y : Word n) :=
  let k := hamming hn x y
  k==1 || k==2

theorem okSound {x y} (h : ok hn x y) : Jump hn x y := by
  simpa [Jump,ok] using h

def test (hn : 0<n) (y : Word n) : Word n → List Nat → List Nat → Bool
  | x, [], _ => ok hn x y
  | _, _::_, [] => false
  | x, j::L, d::ds =>
      let u := rot hn (Check.bits n j) d
      ok hn x u && test hn y u L ds

theorem sound {x y : Word n} {L T} (h : test hn y x L T) :
    Follow hn x (L.map (Check.bits n)) y := by
  induction L generalizing x T with
  | nil => exact .last (okSound (by simpa [test] using h))
  | cons j L ih =>
    cases T with
    | nil => simp [test] at h
    | cons d T =>
      simp only [test,Bool.and_eq_true] at h
      exact .add (okSound h.1) (rep_rot d) (ih h.2)

def all (hn : 0<n) (a : Nat) (L : List Nat) (T : List (List Nat)) : Bool :=
  let x := Check.bits n a
  (List.range n).all fun t => test hn (rot hn x t) x L (T[t]?.getD [])

theorem certify {a m : Nat} {L T} (l : 3≤(a::L).length) (d : (a::L).Nodup)
    (v : (a::L).all (Check.valid hn r)) (c : Check.cover hn r (a::L) m)
    (h : all hn a L T) : Order hn r := by
  refine ⟨Check.bits n a,L.map (Check.bits n),?_,Check.spans d v c,?_⟩
  · simpa using l
  intro t i
  exact sound (List.all_eq_true.mp h t (List.mem_range.mpr i))
end SmallTwo
