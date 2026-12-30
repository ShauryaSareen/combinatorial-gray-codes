import TileBounds
namespace Line.Gap
variable {q h k r i j B E T S : Nat}

theorem zeros (m n : Nat) : Z m++Z n=Z (m+n) := by
  induction m with
  | zero => simp [Z]
  | succ m ih => rw [Nat.succ_add];exact congrArg (List.cons 0) ih

theorem extend {x w : W} (r : Reads x w) (n : Nat) : Reads (x++Z n) w := by
  rcases r with ⟨i,u,s,e⟩|⟨a,s,e⟩
  · by_cases l : i ≤ x.length
    · left
      refine ⟨i,u,s++Z n,?_⟩
      rw [List.drop_append_of_le_length l,List.append_assoc,zeros,Nat.add_comm n,←zeros,
        ←List.append_assoc,e,List.append_assoc]
    · rw [List.drop_eq_nil_of_le (by omega),List.nil_append] at e
      exact .inl ⟨(x++Z n).length,u,s,by simpa using e⟩
  · exact .inr ⟨a,s++Z n,by rw [←List.append_assoc,e,List.append_assoc]⟩

theorem oneMore (hq : 2 ≤ q) (hk : 2 ≤ k) (hh : 1 ≤ h) (hb : k ≤ B) :
    Covers q k (k+h-1) B (1+(q-1)^2*q^(k-2)) := by
  obtain ⟨y,p,t,ok,c⟩ := endUpper hk hq hb
  have z := t.suffix (Z (h-1))
  rw [zeros,show k+(h-1)=k+h-1 by omega] at z
  refine ⟨_,_,z,?_,?_⟩
  · rintro x ⟨w,hw,rfl⟩
    obtain ⟨v,l⟩ := ok w hw
    exact ⟨(valid_append _ _ _).mpr ⟨v,valid_Z (by omega) _⟩,
      by rw [wt_add];simpa [wt,Z,List.countP_replicate] using l⟩
  · intro w l v
    obtain ⟨x,a,b⟩ := c w l v
    exact ⟨_,⟨x,a,rfl⟩,extend b _⟩

theorem growth (hq : 2 ≤ q) (k : Nat) : k+1 ≤ q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left (q^k) hq
    omega

theorem remove_slack {a b c n : Nat} (n0 : c<n) (e : n*a ≤ n*b+c) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro g
  have d := Nat.mul_le_mul_left n g
  rw [Nat.mul_succ] at d
  omega

theorem compatible (hq : 2 ≤ q) (hh : 1 ≤ h)
    (a : Minimum q r h T) (b : Minimum q j h S) :
    low q r T * den q j ≤ S * base q r h := by
  let c := base q r h * (slack q j + den q j)
  let t := c+threshold q h+j+r+1
  let k := j+t+t
  have t0 : c<t := by unfold t;omega
  obtain ⟨e,w,u⟩ := highBound q j h t t k S hq hh (by unfold t;omega)
    (by unfold t;omega) (by omega) (by omega) (by unfold k;omega) b
  have l := lowBound q r h k e k T hq hh (by unfold k t;omega) a w
  have big : t ≤ q^k := Nat.le_trans (by unfold k;omega) (growth hq k)
  apply remove_slack t0
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=k) (show 0<q by omega))
  have p := Nat.mul_le_mul_left (t*den q j) l
  have y := Nat.mul_le_mul_left (base q r h) u
  have z := Nat.mul_le_mul_left (base q r h*den q j) big
  change t*den q j*e ≤ (t*S+slack q j)*q^k at u
  change base q r h*(t*den q j*e) ≤ base q r h*((t*S+slack q j)*q^k) at y
  unfold c
  grind

theorem upperFloor (hq : 2 ≤ q) (hh : 1 ≤ h) (a : Minimum q r h T) :
    (q-1)^2 * den q r ≤ T * (h*q^2) := by
  let c := slack q r * (h*q^2)
  let t := c+threshold q h+r+2
  let k := r+t+t
  have t0 : c<t := by unfold t;omega
  have k0 : 2 ≤ k := by unfold k t;omega
  obtain ⟨e,w,u⟩ := highBound q r h t t k T hq hh (by unfold t;omega)
    (by unfold t;omega) (by omega) (by omega) (by unfold k;omega) a
  have l := allStarts q k h k0 hq hh w
  have l' : (q-1)^2*q^k ≤ h*e*q^2 := by
    have y := Nat.mul_le_mul_right (q^2) l
    rwa [Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel k0] at y
  apply remove_slack t0
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=k) (show 0<q by omega))
  change t*den q r*e ≤ (t*T+slack q r)*q^k at u
  have x := Nat.mul_le_mul_left (t*den q r) l'
  have y := Nat.mul_le_mul_left (h*q^2) u
  unfold c
  grind

theorem lowerCeiling (hq : 2 ≤ q) (hh : 1 ≤ h) (a : Minimum q r h T) :
    low q r T*q^2 ≤ (q-1)^2 * base q r h := by
  let c := 2*base q r h*q^2
  let k := c+r+2
  have k0 : 2 ≤ k := by unfold k;omega
  have e := oneMore hq k0 hh (Nat.le_refl k)
  have l := lowBound _ _ _ _ _ _ _ hq hh (by unfold k;omega) a e
  have t0 : c < q^k := Nat.lt_of_lt_of_le (by unfold k;omega) (growth hq k)
  apply remove_slack t0
  have x := Nat.mul_le_mul_left (q^2) l
  have y : q^2*q^(k-2) = q^k := by rw [←Nat.pow_add,show 2+(k-2)=k by omega]
  have z := congrArg (fun m => base q r h*(q-1)^2*m) y
  dsimp only at z
  unfold c
  grind

theorem width (hq : 2 ≤ q) (hh : 1 ≤ h) (a : Minimum q r h T) :
    T*base q r h*(r+1) ≤ low q r T*den q r*(r+1) + (h+2)*base q r h*den q r := by
  obtain ⟨_,⟨⟨L,c,l⟩,_⟩,z⟩ := minimum_exists q r h hq hh
  have tr := Nat.le_trans (a.2 _ c) (Nat.le_trans (Nat.le_of_eq l) z)
  have g : q*T ≤ low q r T + 2*q^r := by unfold low;omega
  have u := Nat.mul_le_mul_left (q^r*(r+1)*(r+1)) g
  have v := Nat.mul_le_mul_left (q*q^r*(r+1)*h) tr
  have x := Nat.mul_le_mul_left (q^r*q^r*(r+1)*(r+1)) hq
  have f := Nat.mul_le_mul_left (q^r*q^r*q*(r+1)*(h+2)) hh
  unfold base den
  rw [Nat.pow_succ]
  grind
end Line.Gap
#print axioms Line.Gap.compatible
#print axioms Line.Gap.upperFloor
#print axioms Line.Gap.lowerCeiling
#print axioms Line.Gap.width
