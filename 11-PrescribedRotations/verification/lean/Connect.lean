import Bands
import Round
namespace Flux
open DD
variable {V : Type} {F : List (Arc V)} {E : V → V → Prop} {S : List V}
def Link (F : List (Arc V)) (u v : V) := (u,v) ∈ F ∨ (v,u) ∈ F
def PairAt (E : V → V → Prop) (v : V) :=
  ∃ a b, a ≠ b ∧ ∀ z, E v z ↔ z=a ∨ z=b
def Regular (S : List V) (E : V → V → Prop) :=
  (∀ a b, E a b → a∈S ∧ b∈S ∧ a≠b ∧ E b a) ∧ ∀ x ∈ S, PairAt E x
def Connected (S : List V) (E : V → V → Prop) :=
  ∀ l : List V, l ⊆ S → l ≠ [] → (∀ a ∈ l, ∀ b, E a b → b ∈ l) → S ⊆ l

theorem pairMap {V U : Type} [DecidableEq U] (l : List V) (f : V → U) (x : U)
    (nd : l.Nodup) (h : (l.map f).count x=2) :
    ∃ u v, u≠v ∧ ∀ y, (y ∈ l ∧ f y=x) ↔ y=u ∨ y=v := by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter] at h
  let p : V → Bool := fun a => f a == x
  have hs : (l.filter p).Sublist l := List.filter_sublist
  change (l.filter p).length=2 at h
  obtain ⟨u,v,g⟩ : ∃ u v, l.filter p=[u,v] := by
    revert h
    generalize l.filter p = t
    cases t with
    | nil => simp
    | cons u t =>
      cases t with
      | nil => simp
      | cons v t => simp
  have ne := hs.nodup nd
  rw [g] at ne
  simp at ne
  refine ⟨u,v,ne,?_⟩
  intro y
  have m : y ∈ l.filter p ↔ y ∈ [u,v] := by rw [g]
  simpa [p] using m

theorem pairLeft {u : V} {A : List V} (h : (F.map Prod.fst).Perm (A++A))
    (nd : F.Nodup) (na : A.Nodup) (m : u ∈ A) :
    PairAt (fun x y => (x,y) ∈ F) u := by
  classical
  have c := h.count_eq u
  rw [List.count_append,na.count,if_pos m] at c
  obtain ⟨⟨a,b⟩,⟨d,e⟩,ne,q⟩ := pairMap F Prod.fst u nd c
  have f : a=u := ((q (a,b)).mpr (.inl rfl)).2
  have g : d=u := ((q (d,e)).mpr (.inr rfl)).2
  subst a d
  exact ⟨b,e,fun he => ne (by rw [he]),fun z => by simpa using q (u,z)⟩

theorem pairRight {u : V} {B : List V} (h : (F.map Prod.snd).Perm (B++B))
    (nd : F.Nodup) (nb : B.Nodup) (m : u ∈ B) :
    PairAt (fun x y => (y,x) ∈ F) u := by
  classical
  have c := h.count_eq u
  rw [List.count_append,nb.count,if_pos m] at c
  obtain ⟨⟨b,a⟩,⟨e,d⟩,ne,q⟩ := pairMap F Prod.snd u nd c
  have f : a=u := ((q (b,a)).mpr (.inl rfl)).2
  have g : d=u := ((q (e,d)).mpr (.inr rfl)).2
  subst a d
  exact ⟨b,e,fun he => ne (by rw [he]),fun z => by simpa using q (z,u)⟩

theorem regular {A B : List V} (nd : F.Nodup) (ns : (A++B).Nodup)
    (left : (F.map Prod.fst).Perm (A++A)) (right : (F.map Prod.snd).Perm (B++B)) :
    Regular (A++B) (Link F) := by
  obtain ⟨na,nb,d⟩ := List.nodup_append.mp ns
  have hb {x y : V} (m : (x,y) ∈ F) : x ∈ A ∧ y ∈ B := by
    have a := left.subset (List.mem_map_of_mem (f:=Prod.fst) m)
    have b := right.subset (List.mem_map_of_mem (f:=Prod.snd) m)
    simp at a b
    exact ⟨a,b⟩
  constructor
  · intro a b e
    rcases e with g|g
    · obtain ⟨x,y⟩ := hb g
      exact ⟨by simp [x],by simp [y],d a x b y,.inr g⟩
    · obtain ⟨x,y⟩ := hb g
      exact ⟨by simp [y],by simp [x],Ne.symm (d b x a y),.inl g⟩
  · intro x m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨a,b,k,p⟩ := pairLeft left nd na l
      refine ⟨a,b,k,fun y => ?_⟩
      have t : (y,x) ∉ F := fun z => d x l x (hb z).2 rfl
      simpa [Link,t] using p y
    · obtain ⟨a,b,k,p⟩ := pairRight right nd nb r
      refine ⟨a,b,k,fun y => ?_⟩
      have t : (x,y) ∉ F := fun z => d x (hb z).1 x r rfl
      simpa [Link,t] using p y


theorem sizeBound {l : List V} (nd : l.Nodup) (m : l ⊆ S) : l.length ≤ S.length := by
  classical
  induction l generalizing S with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have j := m List.mem_cons_self
    have s : l ⊆ S.erase x := by
      intro v hv
      have ne : v≠x := by intro e;subst v; exact a hv
      exact (List.mem_erase_of_ne ne).mpr (m (List.mem_cons_of_mem _ hv))
    have q := ih b s
    have w := (List.perm_cons_erase j).length_eq
    simp only [List.length_cons] at w ⊢
    omega

theorem Regular.sym (g : Regular S E) {x y : V} (h : E x y) : E y x := (g.1 _ _ h).2.2.2
theorem Regular.ne (g : Regular S E) {x y : V} (h : E x y) : x≠y := (g.1 _ _ h).2.2.1

theorem other (g : Regular S E) {x y : V} (h : E x y) :
    ∃ z, E y z ∧ z≠x ∧ ∀ v, E y v → v=x ∨ v=z := by
  obtain ⟨a,b,d,r⟩ := g.2 y (g.1 _ _ h).2.1
  rcases (r _).mp (g.sym h) with rfl|rfl
  · exact ⟨b,(r _).mpr (.inr rfl),Ne.symm d,fun v => (r v).mp⟩
  · exact ⟨a,(r _).mpr (.inl rfl),d,fun v hv => ((r v).mp hv).symm⟩

structure Growing (S : List V) (E : V → V → Prop) (a b x y : V) (l : List V) : Prop where
  nd : l.Nodup
  sub : l ⊆ S
  route : Route E a l y
  start : E a b
  finish : E x y
  ma : a ∈ l
  mb : b ∈ l
  mx : x ∈ l
  my : y ∈ l
  first : b=y → a=x
  mid : ∀ u ∈ l, u≠a → u≠y → ∀ v, E u v → v∈l ∧ (v=y → u=x)

theorem closePath (g : Regular S E) {a b x y : V} {l : List V}
    (s : Growing S E a b x y l) (con : Connected S E) (ns : S.Nodup) :
    ∃ t u, t.Perm S ∧ Route E a t u ∧ E u a := by
  classical
  induction fuel : S.length-l.length using Nat.strongRecOn generalizing x y l with
  | ind n ih =>
    obtain ⟨z,f,d,p⟩ := other g s.finish
    by_cases m : z ∈ l
    · have e : z=a := by
        apply Classical.byContradiction;intro h
        exact d ((s.mid z m h (g.ne (g.sym f)) y (g.sym f)).2 rfl)
      subst z
      have ab := g.sym s.start
      obtain ⟨c,h,j,q⟩ := other g ab
      have yb : y≠b := fun eq => d (s.first eq.symm)
      have yc := ((q y (g.sym f)).resolve_left yb)
      have sub : S ⊆ l := by
        apply con l s.sub (by intro e;have t:=s.ma;rw [e] at t;cases t)
        intro u mu v r
        by_cases t : u=a
        · subst u
          rcases q v r with rfl|v'
          · exact s.mb
          · rw [v',←yc];exact s.my
        by_cases t' : u=y
        · subst u
          rcases p v r with rfl|rfl
          · exact s.mx
          · exact s.ma
        exact (s.mid u mu t t' v r).1
      refine ⟨l,y,List.perm_iff_count.mpr ?_,s.route,f⟩
      intro u
      rw [s.nd.count,ns.count]
      simp only [show u∈l ↔ u∈S from ⟨@s.sub _,@sub _⟩]
    · have sub : l++[z] ⊆ S := by
        intro u h
        simp at h
        rcases h with h|rfl
        · exact s.sub h
        · exact (g.1 _ _ f).2.1
      have nd : (l++[z]).Nodup := by
        rw [List.nodup_append]
        exact ⟨s.nd,by simp,fun u hu v hv h => by
          simp at hv;subst v;subst u;exact m hu⟩
      have sz := sizeBound nd sub
      simp at sz
      refine ih (S.length-(l++[z]).length) (by simp;omega)
        (x:=y) (y:=z) (l:=l++[z]) ?_ rfl
      refine ⟨nd,sub,s.route.join f (.one _),s.start,f,by simp [s.ma],by simp [s.mb],
        by simp [s.my],by simp,fun eq => False.elim (m (eq ▸ s.mb)),?_⟩
      intro u mu ne nz v hv
      have u' := (List.mem_append.mp mu).resolve_right (by simp [nz])
      by_cases r : u=y
      · subst u
        rcases p v hv with rfl|rfl
        · exact ⟨by simp [s.mx],fun _ => rfl⟩
        · exact ⟨by simp,fun _ => rfl⟩
      have w := (s.mid u u' ne r v hv).1
      exact ⟨by simp [w],fun e => False.elim (m (e ▸ w))⟩


theorem circuit (g : Regular S E) (con : Connected S E) (ns : S.Nodup)
    (ne : S≠[]) : ∃ t a u, t.Perm S ∧ Route E a t u ∧ E u a := by
  obtain ⟨a,m⟩ : ∃ a, a∈S := by cases S with
    | nil => contradiction
    | cons a S => exact ⟨a,List.mem_cons_self⟩
  obtain ⟨b,c,_,q⟩ := g.2 a m
  have e := (q b).mpr (.inl rfl)
  have s : Growing S E a b a b [a,b] := by
    refine ⟨by simp [g.ne e],?_,(Route.one a).join e (.one _),e,e,by simp,by simp,
      by simp,by simp,fun _ => rfl,?_⟩
    · intro x t
      simp at t
      rcases t with rfl|rfl
      · exact m
      · exact (g.1 _ _ e).2.1
    · intro x t u v; simp [u,v] at t
  obtain ⟨t,y,p,r,f⟩ := closePath g s con ns
  exact ⟨t,a,y,p,r,f⟩

theorem mono {R : V → V → Prop} {l : List V} {x y : V}
    (r : Route E x l y) (h : ∀ a b, E a b → R a b) : Route R x l y := by
  induction r with
  | one => exact .one _
  | join _ e _ ih kh => exact ih.join (h _ _ e) kh

variable {n : Nat} {hn : 0<n} {r : Nat}
theorem band_of_connected {s : List (Word n)} {R : Word n → Word n → Prop}
    (span : Spans hn r s) (sz : 3≤s.length) (reg : Regular s R)
    (con : Connected s R) (edges : ∀ a b, R a b → OrbAdj hn a b) : BandCycle hn r := by
  obtain ⟨t,a,b,p,u,v⟩ := circuit reg con (DD.nodup_map span.1) (by intro h; rw [h] at sz; simp at sz)
  have q := p.map (rep hn)
  exact ⟨t,by rwa [p.length_eq],⟨q.nodup_iff.mpr span.1,fun x m => span.2.1 x (p.subset m),
    fun x hx => q.symm.subset (span.2.2 x hx)⟩,a,b,mono u edges,edges _ _ v⟩

def Factor (A B : List V) (G : V → V → Prop) (F : List (Arc V)) :=
  F.Nodup ∧ (F.map Prod.fst).Perm (A++A) ∧ (F.map Prod.snd).Perm (B++B) ∧
    ∀ e ∈ F, G e.1 e.2

/-- A finite descent argument. The improvement can change arbitrarily many edges. -/
theorem descent {A B : List V} {G : V → V → Prop}
    (score : List (Arc V) → Nat) (f : Factor A B G F)
    (step : ∀ H, Factor A B G H → ¬Connected (A++B) (Link H) →
      ∃ J, Factor A B G J ∧ score J < score H) :
    ∃ J, Factor A B G J ∧ Connected (A++B) (Link J) := by
  induction key : score F using Nat.strongRecOn generalizing F with
  | ind k ih =>
    by_cases h : Connected (A++B) (Link F)
    · exact ⟨F,f,h⟩
    obtain ⟨J,t,b⟩ := step F f h
    exact ih (score J) (by omega) t rfl

theorem X09_from_flow {A B : List (Word n)} {D : Int} {L : List (Cell (Word n))}
    (span : Spans hn r (A++B)) (sz : 3≤(A++B).length)
    (hd : 0<D) (ok : Legal D L) (nod : (strip L).Nodup)
    (bip : ∀ e ∈ strip L, e.1 ∈ A ∧ e.2 ∈ B)
    (edges : ∀ e ∈ strip L, OrbAdj hn e.1 e.2) (dem : Demand A B D L)
    (score : List (Arc (Word n)) → Nat)
    (step : ∀ H, Factor A B (OrbAdj hn) H → ¬Connected (A++B) (Link H) →
      ∃ J, Factor A B (OrbAdj hn) J ∧ score J < score H) : BandCycle hn r := by
  have ns := DD.nodup_map span.1
  have d := (List.nodup_append.mp ns).2.2
  obtain ⟨F,sf,nf,l,r'⟩ := twoFactor hd (fun a m g => d a m a g rfl) ok nod bip dem
  have hf : Factor A B (OrbAdj hn) F := ⟨nf,l,r',fun e m => edges e (sf m)⟩
  obtain ⟨J,⟨u,v,w,g⟩,c⟩ := descent score hf step
  apply band_of_connected span sz (regular u ns v w) c
  intro a b e
  rcases e with t | t
  · exact g _ t
  · exact OrbAdj.symm _ _ (g _ t)
end Flux
