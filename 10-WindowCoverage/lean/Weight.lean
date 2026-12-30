import HittingBound
namespace Line
open Finite

theorem total_sub {α : Type} [DecidableEq α] (f : α → Nat) {A D : List α}
    (nd : A.Nodup) (h : ∀ u ∈ A, u ∈ D) : total A f ≤ total D f := by
  induction A generalizing D with
  | nil => exact Nat.zero_le _
  | cons a A ih =>
    have e (L : List α) (m : a ∈ L) : total L f = f a + total (L.erase a) f := by
      induction L with
      | nil => simp at m
      | cons b L j =>
        by_cases z : b=a
        · subst b; simp
        · simp [z,Ne.symm z] at m ⊢
          rw [j m]
          omega
    obtain ⟨d,r⟩ := List.nodup_cons.mp nd
    rw [tot1,e D (h _ (by simp))]
    apply Nat.add_le_add_left
    apply ih r
    intro u hu
    rw [List.mem_erase_of_ne (by rintro rfl;contradiction)]
    exact h _ (.tail _ hu)

theorem total_expand {α β : Type} (f : β → Nat) (L : List α) (g : α → List β) :
    total (L.flatMap g) f = total L (fun a => total (g a) f) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,tot1,←ih]
    simp [total]

theorem total_ge {α : Type} (L : List α) (f : α → Nat) (a : Nat)
    (h : ∀ x ∈ L, a ≤ f x) : L.length*a ≤ total L f := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [tot1,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := ih (fun x hx => h x (.tail _ hx))
    have := h b (by simp)
    omega

def weight (x : W) := 2^(wt x)

theorem weightWords (q t : Nat) (hq : 2 ≤ q) :
    ∃ L : List W, (∀ w, words q t w → w ∈ L) ∧ total L weight = (2*q-1)^t := by
  induction t with
  | zero =>
    refine ⟨[[]],?_,rfl⟩
    intro w hw
    simp [List.length_eq_zero_iff.mp hw.1]
  | succ t ih =>
    obtain ⟨D,g,e⟩ := ih
    let f := fun w : W => (List.range q).map (fun a => a::w)
    refine ⟨D.flatMap f,?_,?_⟩
    · intro w hw
      obtain ⟨l,v⟩ := hw
      cases w with
      | nil => simp at l
      | cons a w =>
        obtain ⟨ha,hv⟩ := (valid_cons _ _ _).mp v
        exact List.mem_flatMap.mpr ⟨w,g w ⟨by simpa using l,hv⟩,
          List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩⟩
    · have c (w : W) (n : Nat) : total ((List.range (n+1)).map (fun a => a::w)) weight =
          weight w + n*(2*weight w) := by
        induction n with
        | zero => simp [total,weight,wt]
        | succ n ih =>
          rw [List.range_succ,List.map_append]
          change (((List.range (n+1)).map (fun a => a::w) ++ [(n+1)::w]).map weight).sum = _
          rw [List.map_append,List.sum_append_nat,←show total ((List.range (n+1)).map (fun a => a::w)) weight =
            (((List.range (n+1)).map (fun a => a::w)).map weight).sum from rfl,ih]
          simp [weight,wt,Nat.pow_succ]
          grind
      have u (v : W) : total (f v) weight=weight v*(2*q-1) := by
        obtain ⟨k,rfl⟩ : ∃ k, q=k+1 := ⟨q-1,by omega⟩
        unfold f
        rw [c,show 2*(k+1)-1=2*k+1 by omega]
        grind
      rw [total_expand,Nat.pow_succ,←e]
      clear e g
      induction D with
      | nil => simp
      | cons a D ih => rw [tot1,tot1,u,ih,Nat.add_mul]

theorem weight_cap {D : List W} (h q t : Nat) (hq : 2 ≤ q)
    (nd : D.Nodup) (v : ∀ u ∈ D, words q t u) (ex : ∀ u ∈ D, t ≤ wt u+h) :
    2^t * D.length ≤ 2^h*(2*q-1)^t := by
  obtain ⟨L,g,e⟩ := weightWords q t hq
  have le := total_sub weight nd (D:=L) (fun w hw => g w (v w hw))
  have z := total_ge D weight (2^(t-h)) (by
    intro w hw
    have := ex w hw
    exact Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2^(h+(t-h))*D.length := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2^h*(D.length*2^(t-h)) := by rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm _ D.length]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans z (Nat.le_trans le (Nat.le_of_eq e)))

theorem bernoulli (a n : Nat) : (a+n)*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ (a+1),←Nat.mul_assoc a ((a+1)^n)]
    have h := Nat.mul_le_mul_right (a+1) ih
    have := Nat.zero_le (n*a^n)
    grind

theorem geometric (a t : Nat) (ht : 8 ≤ t) :
    t^4*a^t ≤ (8*a)^4*(a+1)^t := by
  let n := t/4
  have v : t ≤ 8*(a+n) := by unfold n;omega
  have y : t*a^n ≤ (8*a)*(a+1)^n := by
    have := Nat.mul_le_mul_right (a^n) v
    have := Nat.mul_le_mul_left 8 (bernoulli a n)
    grind
  have z := Nat.pow_le_pow_left y 4
  rw [Nat.mul_pow,Nat.mul_pow (8*a),←Nat.pow_mul,←Nat.pow_mul] at z
  have b := Nat.mul_le_mul z (Nat.pow_le_pow_left (Nat.le_succ a) (t-n*4))
  rw [Nat.mul_assoc,←Nat.pow_add,Nat.mul_assoc ((8*a)^4),←Nat.pow_add,
    show n*4+(t-n*4)=t by unfold n;omega] at b
  exact b

def cutoff (q h : Nat) := 8+2^h*(8*(2*q-1))^4

theorem rare {D : List W} (h q t : Nat) (hq : 2 ≤ q) (ht : cutoff q h ≤ t)
    (nd : D.Nodup) (v : ∀ u ∈ D, words q t u) (ex : ∀ u ∈ D, t ≤ wt u+h) :
    t^3 * D.length ≤ q^t := by
  unfold cutoff at ht
  have w := weight_cap h q t hq nd v ex
  have a := geometric (2*q-1) t (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*q),Nat.mul_pow 2 q] at a
  have p : 0<t*2^t := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = t^4 * (2^t*D.length) := by grind
    _ ≤ t^4 * (2^h*(2*q-1)^t) := Nat.mul_le_mul_left _ w
    _ = 2^h*(t^4*(2*q-1)^t) := by grind
    _ ≤ 2^h*((8*(2*q-1))^4*(2^t*q^t)) := Nat.mul_le_mul_left _ a
    _ = (2^h*(8*(2*q-1))^4)*(2^t*q^t) := by rw [Nat.mul_assoc]
    _ ≤ t*(2^t*q^t) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [Nat.mul_assoc]
end Line
#print axioms Line.rare
