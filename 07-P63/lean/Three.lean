import Star
namespace Three
open Star StarLift
abbrev S := Slot 2
abbrev I := Fin 2 × Fin 3
local instance decS (p : S → Prop) [∀ a, Decidable (p a)] : Decidable (∀ a, p a) :=
  decidable_of_iff (p none ∧ ∀ i, p (some i))
    ⟨fun h a => by cases a with | none => exact h.1 | some i => exact h.2 i,
     fun h => ⟨h _,fun _ => h _⟩⟩
local instance exS (p : S → Prop) [∀ a, Decidable (p a)] : Decidable (∃ a, p a) :=
  decidable_of_iff (p none ∨ ∃ i, p (some i))
    ⟨by rintro (h|⟨i,h⟩); exact ⟨_,h⟩; exact ⟨_,h⟩,
     by rintro ⟨_|i,h⟩; exact .inl h; exact .inr ⟨i,h⟩⟩
local instance decI (p : I → Prop) [∀ a, Decidable (p a)] : Decidable (∀ a, p a) :=
  decidable_of_iff (∀ i j, p (i,j)) ⟨fun h a => h a.1 a.2, fun h _ _ => h _⟩
local instance exI (p : I → Prop) [∀ a, Decidable (p a)] : Decidable (∃ a, p a) :=
  decidable_of_iff (∃ i j, p (i,j))
    ⟨by rintro ⟨i,j,h⟩; exact ⟨_,h⟩,by rintro ⟨⟨i,j⟩,h⟩; exact ⟨i,j,h⟩⟩
def word (z : I) : S → S :=
  let (a,b,c) : S × S × S := match z.1.val,z.2.val with
  | 0,0 => (none,some 0,some 1)
  | 0,1 => (some 0,none,some 1)
  | 0,_ => (some 1,none,some 0)
  | 1,0 => (none,some 1,some 0)
  | 1,1 => (some 0,some 1,none)
  | _,_ => (some 1,some 0,none)
  fun s => match s with
  | none => a
  | some j => if j = 0 then b else c
def color (z : I) : Fin 2 := if z.2 = 1 then next z.1 else z.1
theorem perm : ∀ z : I, (∀ a b, word z a = word z b → a = b) ∧
    (∀ b, ∃ a, word z a = b) := by decide +kernel
def walk (z : I) : Board 2 := ⟨word z,(perm z).1,(perm z).2⟩
theorem cycle : Balanced Edge walk color := by
  refine ⟨?_,?_,?_,?_⟩
  · have all : ∀ a b c : S, a ≠ b → b ≠ c → a ≠ c →
        ∃ z : I, word z none = a ∧ word z (some 0) = b ∧ word z (some 1) = c := by decide +kernel
    rintro ⟨f,inj,onto⟩
    obtain ⟨z,h,g,k⟩ := all (f none) (f (some 0)) (f (some 1))
      (fun e => by cases inj _ _ e) (fun e => by have := inj _ _ e; contradiction)
      (fun e => by cases inj _ _ e)
    refine ⟨z,?_⟩
    have he : word z = f := by
      funext a
      cases a with
      | none => exact h
      | some j =>
        have : j=0 ∨ j=1 := by omega
        rcases this with rfl | rfl
        · exact g
        · exact k
    unfold walk
    congr
  · have sep : ∀ z t : I, (∀ s, word z s = word t s) → z = t := by decide +kernel
    intro z t e
    exact sep z t (fun s => congrArg (fun b : Board 2 => b.atPos s) e)
  · change ∀ j i s, word (follows j i) (swap (color (j,i)) s) = word (j,i) s
    decide +kernel
  · decide +kernel
#print axioms cycle
end Three
