import Surgery
namespace Orbit
namespace Rotation
variable {A : Type} [DecidableEq A]

def pulse (a i : A) : Int := if i=a then 1 else 0

/-- Precomposition by a coordinate permutation moves a single addition
to another single addition over the same background. -/
def Moves (u : A → Int) (f : A → A) (a b : A) :=
  ∀ i, u (f i) + pulse a (f i) = u i + pulse b i

/-- In a commuting action, three different additions with the same
orbit can only be identified by symmetries of the background. -/
theorem collision {u : A → Int} {f g : A → A} {a b c : A}
    (comm : ∀ i, g (f i) = f (g i)) (free : g b ≠ b)
    (ab : a ≠ b) (bc : b ≠ c) (fb : Moves u f a b) (gc : Moves u g a c) :
    f b = a := by
  let w : A → Int := fun i => u i + pulse a i
  have step : ∀ i, w (f i) = w i + pulse b i - pulse a i := by
    intro i; unfold w; rw [fb i]; omega
  have step' : ∀ i, w (g i) = w i + pulse c i - pulse a i := by
    intro i; unfold w; rw [gc i]; omega
  have h := congrArg w (comm b)
  rw [step' (f b),step (g b),step b,step' b] at h
  apply Classical.byContradiction
  intro bad
  simp [pulse,free,bad,bc,Ne.symm ab] at h
  omega

theorem periodic {u : A → Int} {f g : A → A} {a b c : A}
    (comm : ∀ i, g (f i) = f (g i)) (free : g b ≠ b)
    (inj : ∀ i j, f i=f j → i=j)
    (ab : a ≠ b) (bc : b ≠ c) (fb : Moves u f a b) (gc : Moves u g a c) :
    ∀ i, u (f i) = u i := by
  have d := collision comm free ab bc fb gc
  intro i
  have w : f i=a ↔ i=b := ⟨fun t => inj i b (t.trans d.symm),fun e => e.symm ▸ d⟩
  have p := fb i
  simp [pulse,w] at p
  exact p

private theorem addVal {n : Nat} (i d : Fin n) :
    (i+d).val = if i.val+d.val<n then i.val+d.val else i.val+d.val-n := by
  change (i.val+d.val)%n = _
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem rotationPeriodic {n : Nat} {u : Fin n → Int} {a b c : Fin n}
    (d e : Fin n) (ne : e.val≠0) (ab : a≠b) (bc : b≠c)
    (one : Moves u (fun i => i+d) a b)
    (two : Moves u (fun i => i+e) a c) :
    ∀ i, u (i+d)=u i := by
  apply periodic _ _ _ ab bc one two
  · intro i; apply Fin.ext
    change ((i.val + d.val)%n + e.val)%n = ((i.val + e.val)%n + d.val)%n
    rw [Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_assoc,Nat.add_assoc,Nat.add_comm d.val e.val]
  · intro h
    have v := congrArg Fin.val h
    change (b+e).val=b.val at v
    rw [addVal] at v;split at v <;> omega
  · intro i j h
    have v := congrArg Fin.val h
    change (i+d).val=(j+d).val at v
    rw [addVal,addVal] at v;apply Fin.ext;split at v <;> split at v <;> omega
end Rotation
end Orbit
