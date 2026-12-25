import Seed
namespace P62
set_option maxHeartbeats 2000000
abbrev Labels := Nat → Int
/-- Ordinary nonempty walk. The endpoint is excluded when counting visits. -/
inductive Travel (n : Nat) : P → P → Hist → Labels → Prop where
| one {p q i} : Swap n p q i → Travel n p q (pt p) (hit i)
| join {p q s f g u v} : Travel n p q f u → Travel n q s g v →
    Travel n p s (fun z => f z+g z) (fun i => u i+v i)

variable {n a b c d e i j k x y : Nat} {p q s t : P} {W : Cost}

theorem Step.asSwap (h : Step (n+1) a b c d i) (z : legal n p) :
    Swap (n+2) (b::a::p) (d::c::p) i := by
  induction h with
  | hor l u g v => exact .across (insertOK z l u) g v
  | @vert r x f g l u h =>
    have v := Swap.across (x:=r) z f (by omega)
    split
    · exact .after v l (by omega)
    exact .before v (by omega) u
  | back _ r => exact r.rev

theorem Path.zero (h : Path n a b c d W) : W zeroV zeroW = 0 := by
  induction h with
  | single => rfl
  | join _ _ _ u v => dsimp only;rw [u,v];rfl

theorem Path.travel (h : Path (n+1) a b c d W) (z : legal n p)
    (exit : Swap (n+2) (d::c::p) t i) :
    Travel (n+2) (b::a::p) t (fun u => W (fun r x => pt (x::r::p) u) zeroW)
        (fun l => W zeroV (mark l) + hit i l) := by
  induction h generalizing t i with
  | single =>
    simpa [zeroV,Int.zero_add] using Travel.one exit
  | @join a b c d e f g h j U V _ w _ ih jh =>
    have y := (ih (w.asSwap z)).join (jh exit)
    have eq : (fun u => U (fun r x => pt (x::r::p) u) zeroW + zeroW j +
        V (fun r x => pt (x::r::p) u) zeroW) =
        (fun u => U (fun r x => pt (x::r::p) u) zeroW + V (fun r x => pt (x::r::p) u) zeroW) := by
      funext u;unfold zeroW;omega
    rw [eq]
    have eq2 : (fun l => U zeroV (mark l)+mark l j+V zeroV (mark l)+hit i l) =
        (fun l => U zeroV (mark l)+hit j l+(V zeroV (mark l)+hit i l)) := by
      funext l;unfold mark;omega
    rw [eq2]
    exact y

theorem vertex (h : Hamilton (n+1) W) (X : 1≤x) (Y : x≤n+2)
    (A : 1≤a) (B : a≤n+1) :
    W (fun r y => pt (y::r::p) (x::a::q)) zeroW = pt p q := by
  by_cases e : p=q
  · subst q
    have eq : (fun r y => pt (y::r::p) (x::a::p)) = unitV a x := by
      funext r y;simp [pt,unitV,and_comm,eq_comm]
    rw [eq,h.2 a x A B X Y];simp [pt]
  have eq : (fun r y => pt (y::r::p) (x::a::q)) = zeroV := by
    funext r y;simp [pt,zeroV,e]
  rw [eq,h.1.zero];simp [pt,e]

def port (n : Nat) (B : Bool) (p : P) : P :=
  if B then (n+2)::(n+1)::p else (if (n+1)%2=0 then n+2 else 1)::1::p
def shift (n : Nat) (B : Bool) (i : Nat) :=
  if B then i else if (n+1)%2=0 then i+1 else i+2

theorem connector (z : Swap n p q i) (B : Bool) :
    Swap (n+2) (port n B p) (port n B q) (shift n B i) := by
  have e := z.ok
  unfold port shift
  cases B <;> simp only [Bool.false_eq_true,↓reduceIte]
  · split
    · exact .before (.after z (by omega) (by omega)) (by omega) (by omega)
    exact .after (.after z (by omega) (by omega)) (by omega) (by omega)
  exact .before (.before z (by omega) (by omega)) (by omega) (by omega)

def Block (n : Nat) (B : Bool) (p q : P) (i : Nat) (W : Cost) :=
  Travel (n+2) (port n B p) (port n (!B) q)
    (fun u => W (fun r x => pt (x::r::p) u) zeroW)
    (fun l => W zeroV (mark l)+hit (shift n (!B) i) l)

theorem segment (z : Swap n p q i) (B : Bool) (h : Hamilton (n+1) W) :
    Block n B p q i W := by
  cases B
  · exact h.1.rev.travel z.ok.1 (connector z true)
  exact h.1.travel z.ok.1 (connector z false)

/-- Pair corresponding fibres from the two parallel walks. -/
theorem expand (lo : 6≤n) {f : Hist} (h : Duo n p q s t k f) (B : Bool) :
    ∃ F G U V, Travel (n+2) (port n B p) (port n (advance B k) s) F U ∧
      Travel (n+2) (port n B q) (port n (advance B k) t) G V ∧
      (∀ x a z, 1≤x → x≤n+2 → 1≤a → a≤n+1 → F (x::a::z)+G (x::a::z)=f z) ∧
      ∀ i, 1≤i → i≤n+1 → U i+V i=2*(k:Int)*((n:Int)+2) := by
  induction h generalizing B with
  | @one p q s t j g h =>
    have b := (connector g (!B)).ok
    obtain ⟨U,V,u,v,e⟩ := ingredientB (N:=n+1) (j:=shift n (!B) j)
      (by omega) b.2.2.1 (by omega)
    refine ⟨_,_,_,_,segment g B u,segment h B v,?_,?_⟩
    · intro x a z l r a1 a2
      rw [vertex u l r a1 a2,vertex v l r a1 a2]
    intro i l r
    have := e i l r;omega
  | @join p q s t u v a b f g _ _ ih jh =>
    obtain ⟨F,G,U,V,c,d,r,w⟩ := ih B
    obtain ⟨H,I,J,K,l,m,z,y⟩ := jh (advance B a)
    rw [←advance_add]
    refine ⟨_,_,_,_,c.join l,d.join m,?_,?_⟩
    · intro x a p q t j k
      dsimp only;have := r x a p q t j k;have := z x a p q t j k;omega
    intro i g1 g2
    rw [Int.natCast_add,Int.mul_add 2,Int.add_mul]
    have := w i g1 g2;have := y i g1 g2;omega

def Balanced (n : Nat) :=
  ∃ p f u, Travel n p p f u ∧ (∀ z, legal n z → f z=1) ∧
    ∀ i j, 1≤i → i<n → 1≤j → j<n → u i=u j

theorem big (n : Nat) (h : 6≤n) : Balanced (n+2) := by
  obtain ⟨p,q,k,f,d,e,_,w⟩ := parallel n (by omega)
  obtain ⟨F,G,U,V,a,b,c,t⟩ := expand h d true
  rw [advance,if_pos e] at a b
  refine ⟨_,_,_,a.join b,?_,?_⟩
  · intro z m
    cases z with
    | nil => contradiction
    | cons x z =>
      cases z with
      | nil => simp [legal] at m
      | cons y z =>
        simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at m
        exact (c x y z m.1.1 m.1.2 m.2.1.1 m.2.1.2).trans (w z m.2.2)
  intro i j a b c d
  exact (t i a (by omega)).trans (t j c (by omega)).symm
end P62
