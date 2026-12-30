import MixedBase
namespace Mixed
open Multiplier
set_option maxHeartbeats 2000000
variable {g : Nat → Int} {N m d e h : Nat} {c : Int} {a : Nat → Nat}

structure Setup (g : Nat → Int) (e h m : Nat) (c : Int) : Prop where
  p : Per g 262116
  neg : ∀ t, g (t+h)=c*g t
  tri : ∀ t, g t+g (t+87372)+g (t+174744)=0
  scope : (h=131058 ∧ c= -1) ∨ (h=65529 ∧ (c= -1 ∨ c=1))
  mult : (e=1 ∧ (∀ t, isum (fun k => g (t+324*k)) 809=0)) ∨ e=809
  modulus : 2*h=e*m

theorem Setup.per (s : Setup g e h m c) : Per g (2*h) := by
  intro t
  rw [show t+2*h=t+h+h by omega,s.neg,s.neg]
  rcases s.scope with ⟨_,hc⟩ | ⟨_,hc|hc⟩ <;> simp [hc]

theorem killed (s : Setup g e h m c) (x : Nat) (bad : ¬ 2*h∣6*(e*x)) (t : Nat) :
    avg g 262116 (6*(e*x)) t=0 := by
  let d := 6*(e*x)
  let D := d.gcd 262116
  have dv : D∣262116 := Nat.gcd_dvd_right _ _
  have left : D∣d := Nat.gcd_dvd_left _ _
  by_cases p3 : 81∣D
  case neg => exact avgTri s.p s.tri (descend prime3 (by decide : 3^4∣262116) dv p3) t
  by_cases pq : 809∣D
  case neg =>
    rcases s.mult with ⟨_,z⟩|rfl
    · exact avgCancel s.p s.tri z (descend prime809 (by decide : 809^1∣262116) dv pq) t
    exact False.elim (pq (Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right 809 x) 6) (by decide)))
  have q : 65529∣d := Nat.dvd_trans
    ((by decide : Nat.Coprime 81 809).mul_dvd_of_dvd_of_dvd p3 pq) left
  rcases s.scope with ⟨hh,hc⟩|⟨hh,_⟩
  · by_cases p2 : 4∣D
    · rw [hh] at bad
      exact False.elim (bad ((by decide : Nat.Coprime 4 65529).mul_dvd_of_dvd_of_dvd (Nat.dvd_trans p2 left) q))
    have neg (r) : g (r+131058)= -g r := by rw [←hh,s.neg,hc];simp
    exact avgNeg s.p neg (descend prime2 (by decide : 2^2∣262116) dv p2) t
  rw [hh] at bad
  exact False.elim (bad (
    (by decide : Nat.Coprime 2 65529).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_mul_right_of_dvd (by decide : 2∣6) _) q))

def weight (m x y : Nat) : Int := if x%m=y%m then 1 else 0
def w (m h : Nat) (c : Int) (x : Nat) :=
    2*weight m x 0 - weight m x 87372 - weight m x 174744 +
    c*(2*weight m x h - weight m x (87372+h) - weight m x (174744+h))

theorem transport (s : Setup g e h m c) (x y : Nat) :
    x%m=y%m ↔ (e*x)%(2*h)=(e*y)%(2*h) := by
  rw [s.modulus,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  have pe : 0<e := by rcases s.mult with ⟨rfl,_⟩|rfl <;> decide
  exact ⟨congrArg (e*·), Nat.eq_of_mul_eq_mul_left pe⟩


theorem weightMod (s : Setup g e h m c) (x : Nat) : w m h c x = w (2*h) h c (e*x) := by
  have lift (y z : Nat) (hz : e*y%(2*h)=z%(2*h)) :
      weight m x y=weight (2*h) (e*x) z := by unfold weight;simp only [transport s x y,hz]
  rcases s.mult with ⟨he,_⟩|he
  · rw [he,Nat.one_mul]
    have : m=2*h := by rw [s.modulus,he,Nat.one_mul]
    rw [this]
  have adm : h=131058 ∨ h=65529 := s.scope.imp And.left And.left
  unfold w
  rw [lift 0 0 (by simp),lift 87372 174744 (by rcases adm with rfl|rfl <;> rw [he] <;> decide),
      lift 174744 87372 (by rcases adm with rfl|rfl <;> rw [he] <;> decide),
      lift h h (by rcases adm with rfl|rfl <;> rw [he] <;> decide),
      lift (87372+h) (174744+h) (by rcases adm with rfl|rfl <;> rw [he] <;> decide),
      lift (174744+h) (87372+h) (by rcases adm with rfl|rfl <;> rw [he] <;> decide)]
  rw [show ∀ a b d : Int, a-b-d=a-d-b by intros;omega]
  congr 2
  omega

theorem support (s : Setup g e h m c) (x : Nat) (good : 2*h∣6*x) :
    x%(2*h)=0%(2*h) ∨ x%(2*h)=87372%(2*h) ∨ x%(2*h)=174744%(2*h) ∨
    x%(2*h)=h%(2*h) ∨ x%(2*h)=(87372+h)%(2*h) ∨ x%(2*h)=(174744+h)%(2*h) := by
  rcases s.scope with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

theorem off (s : Setup g e h m c) (x : Nat) (bad : ¬ 2*h∣6*x) : w (2*h) h c x=0 := by
  have no (y : Nat) (hy : 2*h∣6*y) : weight (2*h) x y=0 := by
    unfold weight
    apply if_neg
    intro eq
    apply bad
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod,eq,←Nat.mul_mod,Nat.mod_eq_zero_of_dvd hy]
  have adm : h=131058 ∨ h=65529 := s.scope.imp And.left And.left
  unfold w
  rw [no 0 (by simp), no 87372 (by rcases adm with rfl|rfl <;> decide),
      no 174744 (by rcases adm with rfl|rfl <;> decide),no h (by rcases adm with rfl|rfl <;> decide),
      no (87372+h) (by rcases adm with rfl|rfl <;> decide),
      no (174744+h) (by rcases adm with rfl|rfl <;> decide)]
  simp

theorem reflect (s : Setup g e h m c) (x t : Nat) (good : 2*h∣6*x) :
    g (t+x) + g (t+5*x) = g t * w (2*h) h c x := by
  have lift (y z : Nat) (hy : x%(2*h)=y%(2*h)) (hz : (5*y)%(2*h)=z%(2*h)) :
      g (t+x)+g (t+5*x)=g (t+y)+g (t+z) := by
    rw [atMod s.per (x:=t+x) (y:=t+y) (by rw [Nat.add_mod,hy,←Nat.add_mod]),
        atMod s.per (x:=t+5*x) (y:=t+z) (by
          rw [Nat.add_mod,Nat.mul_mod,hy,←Nat.mul_mod,hz,←Nat.add_mod])]
  have adm : h=131058 ∨ h=65529 := s.scope.imp And.left And.left
  have tri := s.tri t
  unfold w weight
  rcases support s x good with eq|eq|eq|eq|eq|eq
  · rw [lift 0 0 eq (by rfl),eq]
    rcases adm with rfl|rfl <;> simp <;> omega
  · rw [lift 87372 174744 eq (by rcases adm with rfl|rfl <;> decide),eq]
    rcases adm with rfl|rfl <;> simp <;> omega
  · rw [lift 174744 87372 eq (by rcases adm with rfl|rfl <;> decide),eq]
    rcases adm with rfl|rfl <;> simp <;> omega
  · rw [lift h h eq (by rcases adm with rfl|rfl <;> decide),s.neg,eq]
    rcases s.scope with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> simp <;> omega
  · rw [lift (87372+h) (174744+h) eq (by rcases adm with rfl|rfl <;> decide),
      ←Nat.add_assoc,←Nat.add_assoc,s.neg,s.neg,eq]
    rcases s.scope with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> simp <;> omega
  · rw [lift (174744+h) (87372+h) eq (by rcases adm with rfl|rfl <;> decide),
      ←Nat.add_assoc,←Nat.add_assoc,s.neg,s.neg,eq]
    rcases s.scope with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> simp <;> omega

theorem weighted (s : Setup g e h m c) (x t : Nat) :
    avg g 262116 (6*(e*x)) (t+e*x) + avg g 262116 (6*(e*x)) (t+5*(e*x)) =
    262116*g t * w m h c x := by
  rw [weightMod s]
  by_cases good : 2*h∣6*(e*x)
  · have red (u : Nat) : avg g 262116 (6*(e*x)) u = 262116*g u := by
      unfold avg
      refine Eq.trans ?_ (const (g u) 262116)
      exact ext (fun i _ => mulPer (perDvd s.per good) i u)
    rw [red,red,←Int.mul_add,reflect s _ _ good,Int.mul_assoc]
  rw [killed s x good,killed s x good,off s _ good]
  simp
end Mixed
