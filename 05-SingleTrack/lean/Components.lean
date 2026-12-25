import Residues
namespace Gray06E
open Gray06D

def track (r : Nat → Nat → Nat) (a i x : Nat) := r (a*i) x
def component (r : Nat → Nat → Nat) (B : List Nat) (u m c : Nat) :=
  (develop (track r u) B m).map (r c)

/-- Pairwise disjoint simple one-flip cycles, of common length l, covering V. -/
def Partition (V : Nat → Prop) (d l : Nat) (F : Nat → List Nat) : Prop :=
  (∀ c < d, (F c).length = l ∧ F c ≠ [] ∧ (F c).Nodup ∧ Walk (loop (F c))) ∧
  (∀ c < d, ∀ k < d, ∀ x ∈ F c, x ∈ F k → c=k) ∧
  (∀ x, V x ↔ ∃ c < d, x ∈ F c)

variable {g : Action} {r : Nat → Nat → Nat}
theorem comp_mem (A : Cyclic g r) {B u m c x} :
    x ∈ component r B u m c ↔ ∃ i < m, ∃ y ∈ B, r (c+u*i) y = x := by
  unfold component
  rw [List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,hi,y,hy,rfl⟩ := develop_mem.mp hz
    exact ⟨i,hi,y,hy,(A.mul c (u*i) y).symm⟩
  · rintro ⟨i,hi,y,hy,rfl⟩
    exact ⟨_,develop_mem.mpr ⟨i,hi,y,hy,rfl⟩,A.mul c (u*i) y⟩

theorem complete_turn (A : Cyclic g r) {u m : Nat} (h : g.period ∣ u*m) (x) :
    track r u m x = x := by
  rw [track,A.reduce,Nat.mod_eq_zero_of_dvd h,A.id]

theorem comp_walk (A : Cyclic g r) {B : List Nat} {u m : Nat}
    (hm : 0 < m) (h : g.period ∣ u*m) (hb : B ≠ [])
    (tr : Walk (B ++ [r u (B.headD 0)])) (c) :
    component r B u m c ≠ [] ∧ Walk (loop (component r B u m c)) := by
  cases B with
  | nil => contradiction
  | cons x xs =>
    have adj : ∀ i v w, oneFlip v w = true → oneFlip (track r u i v) (track r u i w) = true :=
      fun i => A.edge (u*i)
    have succ : ∀ i, track r u i (track r u 1 x) = track r u (i+1) x := by
      intro i
      simp only [track,Nat.mul_add,A.mul]
    have H := develop_walk adj succ (L:=xs) (by simpa [track] using tr) m
    have hh := walk_map (A.edge c) H
    obtain ⟨L,e⟩ := develop_head (r:=track r u) x xs hm
    rw [complete_turn A h,List.map_append,e] at hh
    unfold component
    rw [e]
    simp only [track,Nat.mul_zero,A.id,List.map_cons,List.map_nil] at hh ⊢
    exact ⟨List.cons_ne_nil _ _,hh⟩

theorem partition_aux (A : Cyclic g r) {B : List Nat} {a d m : Nat}
    (hd : 0 < d) (period : g.period = d*m) (cp : Nat.Coprime a m)
    (nonempty : B ≠ []) (nd : B.Nodup)
    (tr : Walk (B ++ [r (d*a) (B.headD 0)]))
    (uniq : ∀ i < g.period, ∀ j < g.period, ∀ x ∈ B, ∀ y ∈ B,
      r i x = r j y → i = j ∧ x = y)
    (cov : ∀ x, FreeWord g x ↔ ∃ i < g.period, ∃ y ∈ B, r i y = x) :
    Partition (FreeWord g) d (m*B.length) (component r B (d*a) m) := by
  have hm : 0 < m := by
    have hp := A.pos
    cases m with
    | zero => simp [period] at hp
    | succ m => omega
  have h : g.period ∣ d*a*m := ⟨a,by rw [period,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm a m]⟩
  have sep : ∀ c < d, ∀ k < d, ∀ i < m, ∀ j < m, ∀ x ∈ B, ∀ y ∈ B,
      r (c+d*a*i) x = r (k+d*a*j) y → c = k ∧ i = j ∧ x = y := by
    intro c hc k hk i hi j hj x hx y hy eq
    rw [A.reduce (c+_),A.reduce (k+_)] at eq
    obtain ⟨e,xy⟩ := uniq _ (Nat.mod_lt _ A.pos) _ (Nat.mod_lt _ A.pos) _ hx _ hy eq
    rw [period] at e
    obtain ⟨e1,e2⟩ := coset_unique hd cp hc hk hi hj e
    exact ⟨e1,e2,xy⟩
  refine ⟨?_,?_,?_⟩
  · intro c hc
    obtain ⟨ne,walk⟩ := comp_walk A hm h nonempty tr c
    refine ⟨by rw [component,List.length_map,develop_length],ne,?_,walk⟩
    have e : component r B (d*a) m c = develop (fun i => r (c+d*a*i)) B m := by
      simp only [component,develop,List.map_flatMap,List.map_map,Function.comp_def,track,A.mul]
    rw [e]
    apply develop_nodup nd
    intro i hi j hj x hx y hy eq
    exact (sep c hc c hc i hi j hj x hx y hy eq).2
  · intro c hc k hk x h1 h2
    obtain ⟨i,hi,y,hy,e⟩ := (comp_mem A).mp h1
    obtain ⟨j,hj,z,hz,e'⟩ := (comp_mem A).mp h2
    exact (sep c hc k hk i hi j hj y hy z hz (e.trans e'.symm)).1
  · intro x
    rw [cov]
    constructor
    · rintro ⟨i,hi,y,hy,rfl⟩
      rw [period] at hi
      obtain ⟨c,hc,k,hk,e⟩ := coset_cover hd cp hi
      exact ⟨c,hc,(comp_mem A).mpr ⟨k,hk,y,hy,by rw [A.reduce (c+_),period,e]⟩⟩
    · rintro ⟨c,hc,hx⟩
      obtain ⟨i,hi,y,hy,rfl⟩ := (comp_mem A).mp hx
      exact ⟨_,Nat.mod_lt _ A.pos,y,hy,(A.reduce _ _).symm⟩
end Gray06E
