import Correct
namespace Flux
namespace Projection
variable {U V : Type}

/-- One bucket groups raw cells that induce the same ordered quotient edge.
The values here already include the doubling for a 2-factor. -/
abbrev Bucket (U V : Type) := Arc V × List (Cell U)
def mass (l : List (Cell U)) := (l.map Prod.snd).sum
def down (b : Bucket U V) : Cell V := (b.1,mass b.2)
def expand (l : List (Bucket U V)) := l.flatMap Prod.snd
def Maps (π : U → V) (b : Bucket U V) :=
  ∀ e ∈ b.2, π e.1.1=b.1.1 ∧ π e.1.2=b.1.2

theorem compress {π : U → V} {L : List (Bucket U V)}
    (h : ∀ b ∈ L, Maps π b) (p : V → Int) :
    unsigned (fun u => p (π u)) (expand L) = unsigned p (L.map down) := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨⟨a,c⟩,w⟩ := b
    have m : ∀ e ∈ w, π e.1.1=a ∧ π e.1.2=c := h _ List.mem_cons_self
    have f : unsigned (fun u => p (π u)) w = mass w * (p a + p c) := by
      clear h
      induction w with
      | nil => simp [unsigned,mass]
      | cons e w iw =>
        obtain ⟨⟨x,y⟩,t⟩ := e
        have k : π x=a ∧ π y=c := m _ List.mem_cons_self
        rw [unsigned,k.1,k.2,iw (fun z g => m z (List.mem_cons_of_mem _ g))]
        simp [mass,Int.add_mul]
    have g := ih (fun z m => h z (List.mem_cons_of_mem _ m))
    simp only [expand,List.flatMap_cons,unsigned_append,List.map_cons,down,unsigned] at g ⊢
    rw [f,g]

def fiberSum (fiber : V → List U) (s : V → Int) (q : U → Int) (S : List V) :=
  total (fun v => s v * total q (fiber v)) S

theorem countOrbit {π : U → V} {fiber : V → List U} {s : V → Int}
    {N : Int} {S : List V}
    (f : ∀ v ∈ S, ∀ x ∈ fiber v, π x=v)
    (orbit : ∀ v ∈ S, s v * (fiber v).length=N) (p : V → Int) :
    fiberSum fiber s (fun u => p (π u)) S = N * total p S := by
  induction S with
  | nil => simp [fiberSum,total]
  | cons v S ih =>
    have g := ih (fun z m => f z (List.mem_cons_of_mem _ m))
      (fun z m => orbit z (List.mem_cons_of_mem _ m))
    have e : ∀ l : List U, l ⊆ fiber v → total (fun u => p (π u)) l = l.length * p v := by
      intro l
      induction l with
      | nil => simp [total]
      | cons a l i =>
        intro sub
        rw [total,f v List.mem_cons_self _ (sub List.mem_cons_self),
          i (fun z m => sub (List.mem_cons_of_mem _ m))]
        simp [Int.add_mul,Int.add_comm]
    unfold fiberSum at g ⊢
    rw [total,total,g,e _ (List.Subset.refl _),←Int.mul_assoc,orbit _ List.mem_cons_self,Int.mul_add]

theorem massBound {l : List (Cell U)} {D : Int} (h : ∀ e ∈ l, 0<e.2 ∧ e.2≤D) :
    0≤mass l ∧ mass l ≤ l.length*D ∧ (l≠[] → 0<mass l) := by
  induction l with
  | nil => simp [mass]
  | cons e l ih =>
    obtain ⟨a,b⟩ := h _ List.mem_cons_self
    have g := ih (fun m u => h m (List.mem_cons_of_mem _ u))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,
      Int.add_mul,Int.one_mul] at g ⊢
    omega

/-- A representative on the chosen side has at most max(2,s) raw
extensions landing at the opposite class. Use the stronger raw bound
when s = 1. -/
def Bounded (N D : Int) (l : List (Cell U)) :=
  l≠[] ∧ ∃ k s : Int, 0<k ∧ 0<s ∧ s*k=N ∧ (l.length:Int) ≤ max 2 s * k ∧
    ∀ e ∈ l, 0<e.2 ∧ e.2≤D ∧ (s=1 → 2*e.2 ≤ D)

theorem bucketCap {N D : Int} {l : List (Cell U)} (pos : 0<D)
    (h : Bounded N D l) : 0<mass l ∧ mass l≤N*D := by
  obtain ⟨ne,k,s,hk,hs,eq,m,g⟩ := h
  obtain ⟨_,u,p⟩ := massBound (D:=D) (fun e r => ⟨(g e r).1,(g e r).2.1⟩)
  refine ⟨p ne,?_⟩
  by_cases one : s=1
  · subst s
    simp only [Int.one_mul] at eq
    subst N
    rw [show max (2:Int) 1=2 by decide] at m
    have half := (massBound (l:=l) (D:=D/2)
      (fun e r => ⟨(g e r).1,by have := (g e r).2.2 rfl;omega⟩)).2.1
    have a := Int.mul_le_mul_of_nonneg_right m (show 0≤D/2 by omega)
    have b := Int.mul_le_mul_of_nonneg_left (show 2*(D/2) ≤ D by omega) (show 0≤k by omega)
    rw [Int.mul_comm 2 k,Int.mul_assoc] at a
    omega
  · rw [show max 2 s=s by omega,eq] at m
    exact Int.le_trans u (Int.mul_le_mul_of_nonneg_right m (by omega))

theorem throughOrbits {A B : List V} {π : U → V} {fiber : V → List U} {s : V → Int}
    {N D : Int} {L : List (Bucket U V)} {b : Bucket U V} {G : V → V → Prop}
    (hn : 0<N) (hd : 0<D) (ns : (A++B).Nodup)
    (f : ∀ v ∈ A++B, ∀ x ∈ fiber v, π x=v)
    (orbit : ∀ v ∈ A++B, s v * (fiber v).length=N)
    (grouped : ∀ t ∈ L, Maps π t)
    (deg : ∀ q, unsigned q (expand L) = D*(2*fiberSum fiber s q (A++B)))
    (cap : ∀ t ∈ L, Bounded N D t.2)
    (nod : (L.map Prod.fst).Nodup)
    (bip : ∀ t ∈ L, t.1.1∈A ∧ t.1.2∈B)
    (good : ∀ t ∈ L, G t.1.1 t.1.2) (m : b ∈ L) :
    ∃ F, b.1 ∈ F ∧ Factor A B G F := by
  have pe : strip (L.map down)=L.map Prod.fst := by
    rw [strip,List.map_map];rfl
  have bp : ∀ e ∈ strip (L.map down), e.1 ∈ A ∧ e.2 ∈ B := by
    rw [pe]; intro e k
    obtain ⟨w,t,rfl⟩ := List.mem_map.mp k
    exact bip w t
  have de : Demand A B (N*D) (L.map down) := by
    apply signedDemand ns bp
    intro p
    rw [←compress grouped,deg,countOrbit f orbit]
    ac_rfl
  have ok : Legal (N*D) (L.map down) := by
    intro e k
    obtain ⟨w,t,rfl⟩ := List.mem_map.mp k
    have z := bucketCap hd (cap _ t)
    exact ⟨Int.le_of_lt z.1,z.2⟩
  have dis := (List.nodup_append.mp ns).2.2
  obtain ⟨F,x,v,d,l,r⟩ := through (Int.mul_pos hn hd)
    (fun a j g => dis a j a g rfl) ok (by rwa [pe]) bp de (List.mem_map_of_mem (f:=down) m)
    (bucketCap hd (cap _ m)).1
  refine ⟨F,x,d,l,r,?_⟩
  intro e k
  rw [pe] at v
  obtain ⟨w,t,rfl⟩ := List.mem_map.mp (v k)
  exact good _ t
end Projection
end Flux

namespace Orbit.Rotation
variable {n : Nat} {u : Fin n → Int} {a : Fin n} {I S : List (Fin n)}

theorem extensionBound (nd : I.Nodup) (same : ∀ b ∈ I, ∃ d : Fin n,
    Moves u (fun i => i+d) a b)
    (stab : ∀ d : Fin n, (∀ i, u (i+d) = u i) → d ∈ S)
    : I.length ≤ max 2 S.length := by
  classical
  by_cases n2 : I.length ≤ 2
  · omega
  have zero : ∃ z : Fin n, ∀ i, i+z=i := by
    have hn := a.isLt
    refine ⟨⟨0,by omega⟩,fun i => ?_⟩
    apply Fin.ext
    change (i.val+0)%n=i.val
    exact Nat.mod_eq_of_lt i.isLt
  obtain ⟨z,hz⟩ := zero
  have exist (b : Fin n) : ∃ d : Fin n, b ∈ I →
      Moves u (fun i => i+d) a b ∧ d ∈ S := by
    by_cases m : b ∈ I
    · by_cases eq : a=b
      · subst b
        exact ⟨z,fun _ => ⟨fun i => by simp [hz],stab z (by simp [hz])⟩⟩
      obtain ⟨d,f⟩ := same _ m
      have third : ∃ c ∈ I, a≠c ∧ b≠c := by
        apply Classical.byContradiction
        intro bad
        have sub : I ⊆ [a,b] := by
          intro c mc
          apply Classical.byContradiction
          intro no
          simp at no
          exact bad ⟨c,mc,Ne.symm no.1,Ne.symm no.2⟩
        exact n2 (Flux.sizeBound nd sub)
      obtain ⟨c,mc,ac,bc⟩ := third
      obtain ⟨e,g⟩ := same _ mc
      have ne : e.val≠0 := by
        intro he
        have ae : a+e=a := by
          apply Fin.ext
          change (a.val+e.val)%n=a.val
          rw [he,Nat.add_zero,Nat.mod_eq_of_lt a.isLt]
        have q := g a
        simp [pulse,ae,ac] at q
        omega
      exact ⟨d,fun _ => ⟨f,stab d (rotationPeriodic d e ne eq bc f g)⟩⟩
    · exact ⟨z,fun c => False.elim (m c)⟩
  let k (x : Fin n) := Classical.choose (exist x)
  have g (x : Fin n) (m : x∈I) : Moves u (fun i => i+k x) a x ∧ k x ∈ S :=
    Classical.choose_spec (exist x) m
  have sub : I.map k ⊆ S := by
    intro d h
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
    exact (g _ m).2
  have nod : (I.map k).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y mx my xy e
    have h1 := (g x mx).1 x
    have h2 := (g y my).1 x
    change k x=k y at e
    rw [e] at h1
    simp [pulse,show x≠y from xy] at h1 h2
    omega
  have w := Flux.sizeBound nod sub
  rw [List.length_map] at w
  omega
end Orbit.Rotation
