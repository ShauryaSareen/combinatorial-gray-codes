import Bounds

namespace Tracks
variable {n P : Nat}
def tone (n b : Nat) (w : List Bool) := decide (pop (bits w) n % 2 = b)

theorem half_count (k : Nat) (f : Nat → Bool)
    (h : ∀ t, f (t+1) = !(f t)) :
    ((List.range (2*k)).filter f).length=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,List.range_succ,List.range_succ,List.filter_append,List.filter_append]
    cases e : f (2*k) <;> simp [ih,h,e]

theorem half_visited (C : Code n P) {b : Nat} (hb : b<2) :
    2 * ((visited C).filter (tone n b)).length = P := by
  have e : 2 ∣ P := Nat.dvd_trans (Nat.dvd_mul_right _ _) (periodDiv C)
  obtain ⟨k,hk⟩ := e
  let f := fun t => tone n b (tab n (row C t))
  have he (t : Nat) : f t = decide ((pop (row C 0) n + t)%2 = b) := by
    have eq : pop (bits (tab n (row C t))) n = pop (row C t) n :=
      cntEq (by intro i hi; simp only [bits_tab hi])
    simp only [f,tone,eq,walkParity]
  have hf (t : Nat) : f (t+1) = !(f t) := by
    rw [he,he]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  rw [visited,List.filter_map,List.length_map]
  change 2 * ((List.range P).filter f).length = P
  rw [hk,half_count k f hf]

theorem shore_bound (C : Code n P) (L : List (List Bool))
    (hl : ∀ t, t<P → tab n (row C t) ∈ L) {b : Nat} (hb : b<2) :
    P ≤ 2 * (L.filter (tone n b)).length := by
  have h : ((visited C).filter (tone n b)).Nodup :=
    List.filter_sublist.nodup (visited_nodup C)
  have e : ∀ a, a ∈ (visited C).filter (tone n b) → a ∈ L.filter (tone n b) := by
    intro a ha
    obtain ⟨hh,hb'⟩ := List.mem_filter.mp ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hh
    exact List.mem_filter.mpr ⟨hl t (List.mem_range.mp ht),hb'⟩
  exact (half_visited C hb) ▸ Nat.mul_le_mul_left 2 (count_subset h e)

def shore (n b : Nat) (L : List (List Bool)) := (L.filter (tone n b)).length

theorem shore_add (n : Nat) (L : List (List Bool)) : shore n 0 L + shore n 1 L = L.length := by
  unfold shore
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases Nat.mod_two_eq_zero_or_one (pop (bits a) n) with ha|ha <;>
      simp only [List.filter_cons,tone,ha] <;> simp <;> omega

theorem parityCapacity (C : Code n P) (L : List (List Bool))
    (hl : ∀ t, t<P → tab n (row C t) ∈ L) :
    P + (max (shore n 0 L) (shore n 1 L) - min (shore n 0 L) (shore n 1 L)) ≤ L.length := by
  have a : P ≤ 2 * shore n 0 L := shore_bound C L hl (by decide)
  have b : P ≤ 2 * shore n 1 L := shore_bound C L hl (by decide)
  have c := shore_add n L
  omega

def Eligible (C : Code n P) (w : List Bool) :=
  ∀ d π z, Signed C d π z → (∀ i, i<n → π i<n) → ¬ P ∣ d →
    ¬ Fixes n π z (bits w)

open Classical in
noncomputable def freeWords (C : Code n P) := (cube n).filter (fun w => decide (Eligible C w))

theorem signedCapacity (C : Code n P) :
    P + (max (shore n 0 (freeWords C)) (shore n 1 (freeWords C)) -
      min (shore n 0 (freeWords C)) (shore n 1 (freeWords C))) ≤ (freeWords C).length := by
  classical
  apply parityCapacity C
  intro t _
  unfold freeWords
  refine List.mem_filter.mpr ⟨cube_mem.mpr (by simp [tab]),decide_eq_true ?_⟩
  intro d π z h hp hd hf
  apply avoided h hd t
  intro i hi
  have he := hf i hi
  rwa [bits_tab hi,bits_tab (hp i hi)] at he

theorem excludesComplement (C : Code n P) (d : Nat)
    (hc : ∀ t, C.f (t+d) = !C.f t) : d%2=n%2 := by
  have h : Signed C d id (fun _ => true) := by
    intro i _ t
    rw [show t+d+C.a i=t+C.a i+d by omega,hc]
    simp
  have q := signedParity h (fun _ hi => hi)
  simpa [pop,cntConst] using q

theorem oddTrivial (C : Code n P) (hn : n%2=1) (hp : 4 ∣ P)
    {d : Nat} (h : ∀ t, change C.f (t+d) = change C.f t) : P ∣ d := by
  rcases transitionPeriod C d h with a|⟨b,_,g⟩
  · exact a.1
  · have e := excludesComplement C d g
    have f := Nat.dvd_trans hp b
    omega

end Tracks
