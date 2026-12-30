import Partition
namespace Deletion
variable {G : Type} {S : List G}
structure Group (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  left : ∀ x, mul one x = x
  right : ∀ x, mul x one = x
  linv : ∀ x, mul (inv x) x = one
  rinv : ∀ x, mul x (inv x) = one

variable (g : Group G)
local infixl:70 " ⋆ " => g.mul

theorem leftCancel (x y z : G) (h : x ⋆ y = x ⋆ z) : y=z := by
  have e := congrArg (g.mul (g.inv x)) h
  simpa only [←g.assoc,g.linv,g.left] using e
theorem rightCancel (x y z : G) (h : y ⋆ x = z ⋆ x) : y=z := by
  have e := congrArg (fun w => w ⋆ g.inv x) h
  simpa only [g.assoc,g.rinv,g.right] using e

theorem sameSize (nd : S.Nodup) (f : G → G)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x=y) : (S.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun hx hy ne e => ne (inj _ hx _ hy e)) nd

variable [DecidableEq G]
theorem onto (nd : S.Nodup) (f : G → G)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x=y)
    (inside : ∀ x ∈ S, f x ∈ S) (y : G) (hy : y ∈ S) : ∃ x ∈ S, f x=y := by
  by_cases h : y ∈ S.map f
  · exact List.mem_map.mp h
  have d := List.nodup_cons.mpr ⟨h,sameSize nd f inj⟩
  have b := SparseGraph.small _ S d (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|m
    · exact hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    exact inside _ hu)
  simp at b;omega

def Subgroup (H : List G) :=
  g.one ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, x ⋆ y ∈ H) ∧ (∀ x ∈ H, g.inv x ∈ H)

def Equivalent (S : List G) (p : G) (t : G → G) :=
  ∀ y ∈ S, ∀ w, (w ∈ S ∧ w ≠ y) ↔ ∃ x ∈ S, x ≠ p ∧ t y ⋆ x = w

theorem rigid (nd : S.Nodup) (size : 3≤S.length) (p : G) (_hp : p ∈ S)
    (t : G → G) (eq : Equivalent g S p t) :
    ∃ H : List G, H.Nodup ∧ H.length = S.length ∧ Subgroup g H ∧
      ∃ x, ∀ w, w ∈ S ↔ ∃ a ∈ H, a ⋆ x=w := by
  have inj (u) (hu : u ∈ S) (v) (hv : v ∈ S) (e : t u=t v) : u=v := by
    by_cases d : u=v
    · exact d
    obtain ⟨x,hx,nx,k⟩ := (eq v hv u).mp ⟨hu,d⟩
    exact False.elim (((eq u hu u).mpr ⟨x,hx,nx,by rw [e,k]⟩).2 rfl)
  let H := S.map t
  have ndh : H.Nodup := sameSize nd t inj
  have acts (a) (ha : a ∈ H) (z) (hz : z ∈ S) (ne : z ≠ p) : a ⋆ z ∈ S := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact ((eq y hy _).mpr ⟨z,hz,ne,rfl⟩).1
  have covers (z) (hz : z ∈ S) (ne : z ≠ p) (w) (hw : w ∈ S) :
      ∃ a ∈ H, a ⋆ z=w := by
    obtain ⟨y,hy,ey⟩ := onto nd (fun v => t v ⋆ z)
      (fun u hu v hv e => inj u hu v hv (rightCancel g _ _ _ e))
      (fun v hv => acts _ (List.mem_map.mpr ⟨v,hv,rfl⟩) z hz ne) w hw
    exact ⟨t y,List.mem_map.mpr ⟨y,hy,rfl⟩,ey⟩
  have avoid (q : G) : ∃ z ∈ S, z ≠ p ∧ z ≠ q := by
    apply Classical.byContradiction
    intro e
    have b := SparseGraph.small _ [p,q] nd (by
      intro v hv
      by_cases u : v=p
      · simp [u]
      by_cases w : v=q
      · simp [w]
      exact False.elim (e ⟨v,hv,u,w⟩))
    simp at b;omega
  have prod (a) (ha : a ∈ H) (b) (hb : b ∈ H) : a ⋆ b ∈ H := by
    obtain ⟨z,hz,nz,bz⟩ := avoid (g.inv b ⋆ p)
    have ne : b ⋆ z ≠ p := by
      intro e;apply bz;rw [←e,←g.assoc,g.linv,g.left]
    obtain ⟨c,hc,q⟩ := covers z hz nz _ (acts _ ha _ (acts _ hb z hz nz) ne)
    rw [←rightCancel g z c (a ⋆ b) (by rw [g.assoc,q])]
    exact hc
  obtain ⟨z,hz,nz,_⟩ := avoid p
  obtain ⟨a,ha,ea⟩ := covers z hz nz z hz
  have idH : g.one ∈ H := (rightCancel g z a g.one (ea.trans (g.left z).symm)) ▸ ha
  have invH (u) (hu : u ∈ H) : g.inv u ∈ H := by
    obtain ⟨v,hv,e⟩ := onto ndh (g.mul u) (fun _ _ _ _ => leftCancel g u _ _)
      (prod _ hu) g.one idH
    exact (leftCancel g u v (g.inv u) (e.trans (g.rinv u).symm)) ▸ hv
  refine ⟨H,ndh,List.length_map t,⟨idH,prod,invH⟩,z,fun w => ⟨covers z hz nz w,?_⟩⟩
  rintro ⟨u,hu,rfl⟩
  exact acts u hu z hz nz
end Deletion
#print axioms Deletion.rigid

namespace Deletion
variable {G : Type} [DecidableEq G] (g : Group G)
local infixl:70 " ⋆ " => g.mul

theorem classification (S : List G) (nd : S.Nodup) (size : 3≤S.length)
    (p : G) (hp : p ∈ S) :
    (∃ t, Equivalent g S p t) ↔
    (∃ H : List G, H.Nodup ∧ H.length = S.length ∧ Subgroup g H ∧
      ∃ x, ∀ w, w ∈ S ↔ ∃ a ∈ H, a ⋆ x=w) := by
  constructor
  · rintro ⟨t,ht⟩
    exact rigid g nd size p hp t ht
  rintro ⟨H,_,_,⟨_,prod,inv⟩,z,m⟩
  obtain ⟨b,hb,eb⟩ := (m p).mp hp
  let t := fun y => (y ⋆ g.inv z) ⋆ g.inv b
  refine ⟨t,?_⟩
  intro y hy w
  obtain ⟨c,hc,ec⟩ := (m y).mp hy
  have ty : t y ∈ H := by
    unfold t
    rw [←ec,g.assoc c,g.rinv,g.right]
    exact prod c hc _ (inv b hb)
  have yp : t y ⋆ p = y := by
    unfold t
    rw [←eb,g.assoc _ (g.inv b),←g.assoc (g.inv b),g.linv,g.left,g.assoc,g.linv,g.right]
  have mulS (u) (hu : u ∈ H) (v) (hv : v ∈ S) : u ⋆ v ∈ S := by
    obtain ⟨a,ha,rfl⟩ := (m v).mp hv
    exact (m _).mpr ⟨_,prod u hu a ha,g.assoc _ _ _⟩
  constructor
  · rintro ⟨hw,ne⟩
    have h : t y ⋆ (g.inv (t y) ⋆ w) = w := by rw [←g.assoc,g.rinv,g.left]
    exact ⟨_,mulS _ (inv _ ty) _ hw,fun e => ne (h.symm.trans ((congrArg (g.mul (t y)) e).trans yp)),h⟩
  · rintro ⟨v,hv,ne,rfl⟩
    exact ⟨mulS _ ty _ hv,fun e => ne (leftCancel g _ _ _ (e.trans yp.symm))⟩
end Deletion
#print axioms Deletion.classification
