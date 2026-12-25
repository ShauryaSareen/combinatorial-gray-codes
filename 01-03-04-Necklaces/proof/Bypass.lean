import Ports
open DD Flux Merge Reserve
namespace Universal
variable {V : Type} {A B : List V} {F T X : List (Arc V)} {G : V → V → Prop}
  {q : V → Prop} {a b : V}

/-- The virtual edge (a,b) supplies the two missing degrees. It need not be legal.
T preserves connections outside q. Within q all vertices except at most one
connected piece can already reach a. X records exterior edges available for a detour. -/
structure Opening (A B : List V) (G : V → V → Prop) (F : List (Arc V))
    (q : V → Prop) (T X : List (Arc V)) (a b : V) : Prop where
  first : q a
  last : q b
  degrees : Twice A B (((a,b)::X)++T)
  valid : ∀ e∈T,G e.1 e.2
  outer : ∀ e∈X, ¬q e.1 ∧ ¬q e.2 ∧ G e.1 e.2
  keep : Preserves (Shore (A++B) q) F T
  residue : ∀ u∈A++B,∀ v∈A++B,q u → q v →
    ¬Tied T (a,u) → ¬Tied T (a,v) → Tied T (u,v)

/-- From a reachable left end, use a legal edge and traverse an X edge in reverse. -/
inductive Live (G : V → V → Prop) (X : List (Arc V)) (a : V) : V → Prop where
  | start : Live G X a a
  | hop {u : V} {e : Arc V} : Live G X a u → e∈X → G u e.2 → Live G X a e.1

def Detour (G : V → V → Prop) (X : List (Arc V)) (a b : V) :=
  ∃ e∈X, Live G X a e.1 ∧ G e.1 b

def Bypass (G : V → V → Prop) (a b : V) (x y : V) := G x y ∧ (x≠a ∨ y≠b)

theorem tight {p : Cut V} (ok : ∀ e∈X, p e.1 → p e.2) :
    net p X≤0 ∧ (net p X=0 → ∀ e∈X,p e.1 ↔ p e.2) := by
  induction X with
  | nil => simp [net]
  | cons e L ih =>
    obtain ⟨j,k⟩ := ih (fun f m => ok f (List.mem_cons_of_mem _ m))
    have o := ok _ List.mem_cons_self
    have s : change p e≤0 ∧ (change p e=0 → (p e.1 ↔ p e.2)) := by
      cases h : p e.1 <;> cases l : p e.2 <;> simp_all [change,val]
    rw [net]
    refine ⟨by omega,?_⟩
    intro z d m
    rcases List.mem_cons.mp m with rfl|t
    · exact s.2 (by omega)
    exact k (by omega) _ t

theorem routed (h : Opening A B G F q T X a b) (d : Detour G X a b) :
    Fits (a::X.map Prod.fst) (b::X.map Prod.snd) (Bypass G a b) := by
  intro p sealed
  have cons (e : Arc V) (m : e∈X) : Bypass G a b e.1 e.2 :=
    ⟨(h.outer _ m).2.2,Or.inl (fun w => (h.outer _ m).1 (w.symm ▸ h.first))⟩
  have l (e : Arc V) (m : e∈X) : e.1∈a::X.map Prod.fst :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem m)
  have r (e : Arc V) (m : e∈X) : e.2∈b::X.map Prod.snd :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem m)
  obtain ⟨le,eq⟩ := tight (p:=p) (X:=X) (fun e m => sealed _ (l e m) _ (r e m) (cons e m))
  have w : diff (a::X.map Prod.fst) (b::X.map Prod.snd) p = val p a - val p b + net p X := by
    rw [(netDef p X).2];simp only [diff,Flux.total];omega
  rw [w]
  apply Int.le_of_not_gt
  intro fail
  have step : p a ∧ ¬p b ∧ net p X=0 := by
    cases i : p a <;> cases j : p b <;> simp [val,i,j] at fail ⊢ <;> omega
  have walk (u) (k : Live G X a u) : u∈a::X.map Prod.fst ∧ p u := by
    induction k with
    | start => exact ⟨List.mem_cons_self,step.1⟩
    | @hop u e _ m g ih =>
      have ne : e.2≠b := fun z => (h.outer _ m).2.1 (z.symm ▸ h.last)
      exact ⟨l e m,(eq step.2.2 e m).mpr (sealed _ ih.1 _ (r e m) ⟨g,.inr ne⟩ ih.2)⟩
  obtain ⟨e,m,t,g⟩ := d
  have ne : e.1≠a := fun z => (h.outer _ m).1 (z.symm ▸ h.first)
  exact step.2.1 (sealed _ (l e m) _ List.mem_cons_self ⟨g,.inl ne⟩ (walk _ t).2)

theorem noDetour (nd : (A++B).Nodup) (opt : Extremal A B G F q)
    (h : Opening A B G F q T X a b) : ¬Detour G X a b := by
  intro d
  have l := h.degrees.1
  have r := h.degrees.2
  rw [List.map_append,List.map_cons] at l r
  have dis : ∀ x∈a::X.map Prod.fst,∀ y∈b::X.map Prod.snd,x≠y := by
    intro x mx y my
    have i := l.subset (List.mem_append.mpr (.inl mx))
    have j := r.subset (List.mem_append.mpr (.inl my))
    exact (List.nodup_append.mp nd).2.2 _ (by simpa using i) _ (by simpa using j)
  obtain ⟨Y,yl,yr,yg⟩ := hall dis (by simp) (routed h d)
  have c : Cover A B G (Y++T) := by
    refine ⟨⟨by rw [List.map_append];exact (yl.append_right _).trans l,
      by rw [List.map_append];exact (yr.append_right _).trans r⟩,?_⟩
    intro e m
    rcases List.mem_append.mp m with j|j
    · exact (yg _ j).1
    exact h.valid _ j
  have sub := List.subset_append_right Y T
  have k : Preserves (Shore (A++B) q) F (Y++T) :=
    fun x y hx hy i => tiedMono (h.keep _ _ hx hy i) sub
  obtain ⟨⟨x,y⟩,m,hx⟩ := List.mem_map.mp (yl.symm.subset List.mem_cons_self)
  change x=a at hx
  subst x
  have j : (a,y)∈Y++T := List.mem_append.mpr (.inl m)
  have ne : y≠b := (yg _ m).2.resolve_left (fun e => e rfl)
  have sh : Shore (A++B) q y := by
    refine ⟨(c.ends j).2,?_⟩
    have my : y∈b::X.map Prod.snd := yr.subset (List.mem_map_of_mem m)
    obtain ⟨e,t,rfl⟩ := List.mem_map.mp ((List.mem_cons.mp my).resolve_left ne)
    exact (h.outer _ t).2.1
  have avoid (u) (hu : Isolated (A++B) q (Y++T) u) : q u ∧ ¬Tied T (a,u) :=
    ⟨Classical.byContradiction fun z => hu.2 u ⟨hu.1,z⟩ (tieSelf _ _),
      fun z => hu.2 y sh (transTie (revTie (tiedMono z sub)) (tiedMem j))⟩
  obtain ⟨u,v,hu,hv,bad⟩ := twoIslands opt c k ⟨a,(c.ends j).1,h.first,y,sh,tiedMem j⟩
  exact bad (tiedMono (h.residue u hu.1 v hv.1 (avoid _ hu).1 (avoid _ hv).1
    (avoid _ hu).2 (avoid _ hv).2) sub)

end Universal
#print axioms Universal.noDetour

namespace Universal
variable {V : Type} {A B : List V} {F T X : List (Arc V)} {G : V → V → Prop}
  {q : V → Prop} {a b : V}

/-- For a fixed opening, all Hall inequalities reduce exactly to one
directed reachability search, even when ends occur repeatedly. -/
theorem path_iff (nd : (A++B).Nodup) (h : Opening A B G F q T X a b) :
    Detour G X a b ↔ Fits (a::X.map Prod.fst) (b::X.map Prod.snd) (Bypass G a b) := by
  classical
  refine ⟨routed h,?_⟩
  intro ok
  apply Classical.byContradiction
  intro bad
  have l := h.degrees.1
  have r := h.degrees.2
  rw [List.map_append,List.map_cons] at l r
  have left (u) (m : u∈a::X.map Prod.fst) : u∈A := by
    have t := l.subset (List.mem_append.mpr (.inl m))
    simpa using t
  have right (u) (m : u∈b::X.map Prod.snd) : u∉A := by
    have t := r.subset (List.mem_append.mpr (.inl m))
    exact fun s => (List.nodup_append.mp nd).2.2 _ s _ (by simpa using t) rfl
  let adj := fun v => ∃ u,Live G X a u ∧ Bypass G a b u v
  let p : Cut V := fun v => decide (if v∈A then Live G X a v else adj v)
  have pl (u) (m : u∈a::X.map Prod.fst) : p u ↔ Live G X a u := by simp [p,left u m]
  have pr (u) (m : u∈b::X.map Prod.snd) : p u ↔ adj u := by simp [p,right u m]
  have k := ok p fun u mu v mv z g => (pr _ mv).mpr ⟨u,(pl _ mu).mp g,z⟩
  have pa : p a := (pl _ List.mem_cons_self).mpr .start
  have pb : ¬p b := by
    intro m
    obtain ⟨u,t,gu,hne⟩ := (pr _ List.mem_cons_self).mp m
    cases t with
    | start => exact hne.elim (fun e => e rfl) (fun e => e rfl)
    | @hop v e z j g => exact bad ⟨e,j,.hop z j g,gu⟩
  have ties (e) (m : e∈X) : p e.1 ↔ p e.2 := by
    rw [pl _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m)),
      pr _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m))]
    constructor
    · exact fun t => ⟨e.1,t,(h.outer _ m).2.2,.inl (fun w => (h.outer _ m).1 (w.symm ▸ h.first))⟩
    rintro ⟨u,t,g,_⟩
    exact .hop t m g
  have z (W : List (Arc V)) (s : W ⊆ X) : net p W=0 := by
    induction W with
    | nil => rfl
    | cons e W ih =>
      rw [net,ih (fun _ m => s (List.mem_cons_of_mem _ m))]
      simp [change,val,ties e (s List.mem_cons_self)]
  have j := z X (List.Subset.refl _)
  rw [(netDef p X).2] at j
  simp only [diff,Flux.total] at k
  have i : val p a=1 := by simp [val,pa]
  have t : val p b=0 := by simp [val,pb]
  omega

/-- Cutting one edge in q and at most one per exterior component
automatically gives an opening. -/
theorem cutOne (opt : Extremal A B G F q) (pf : F.Perm (((a,b)::X)++T))
    (qa : q a) (ext : ∀ e∈X,¬q e.1) (sp : Sparse q F ((a,b)::X)) :
    Opening A B G F q T X a b := by
  have de : Twice A B (((a,b)::X)++T) :=
    ⟨(pf.symm.map _).trans opt.1.1.1.1,(pf.symm.map _).trans opt.1.1.1.2⟩
  have cq : Closed q (((a,b)::X)++T) := fun e m => opt.2.1 _ (pf.symm.subset m)
  have me : (a,b)∈F := pf.symm.subset List.mem_cons_self
  have qb : q b := (opt.2.1 _ me).mp qa
  refine ⟨qa,qb,de,fun e m => opt.1.1.2 _ (pf.symm.subset
    (List.mem_append.mpr (.inr m))),?_,?_,?_⟩
  · intro e m
    have j : e∈F := pf.symm.subset (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl m)))
    exact ⟨ext e m,fun v => ext e m ((opt.2.1 _ j).mpr v),opt.1.1.2 e j⟩
  · exact preserves (Y:=[]) opt pf sp
  intro u mu v _ qu _ bad _
  apply False.elim
  apply bad
  intro p cl
  have closed : Closed (fun z => q z ∧ p z) F := by
    intro e m
    have k := opt.2.1 _ m
    rcases List.mem_cons.mp (pf.subset m) with rfl|j
    · exact and_congr k (separatedTie de cl q cq qa ext)
    rcases List.mem_append.mp j with i|i
    · simp [←k,ext e i]
    exact and_congr k (cl _ i)
  have d := indivisible opt (opt.1.1.ends me).1 mu qa qu _ closed
  simpa [qa,qu] using d

end Universal
#print axioms Universal.cutOne
#print axioms Universal.path_iff
