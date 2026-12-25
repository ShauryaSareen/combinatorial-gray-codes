import Matrix
open DD Flux
namespace BandFlow
variable {n r : Nat} {hn : 0<n} {x y : Word n}

theorem indices (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨?_,Check.nodupBy ih ?_⟩
    · intro h
      obtain ⟨v,_,e⟩ := List.mem_map.mp h
      have := congrArg Fin.val e
      simp at this
    · intro a _ b _ e
      apply Fin.ext
      have := congrArg Fin.val e
      simpa using this

def shift (hn : 0<n) (d : Nat) (i : Fin n) : Fin n :=
  ⟨(d+i.val)%n,Nat.mod_lt _ hn⟩

theorem shift_cancel (hn : 0<n) (d : Nat) (i : Fin n) :
    shift hn (n-d%n) (shift hn d i)=i := by
  apply Fin.ext
  change (n-d%n+((d+i.val)%n))%n=i.val
  rw [←Nat.mod_add_mod d n i.val, Nat.add_mod_mod, ←Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ hn)),Nat.add_mod_left,Nat.mod_eq_of_lt i.isLt]

theorem wt_le (d : Nat) : weight (rot hn x d) ≤ weight x := by
  let T := (List.finRange n).filter (rot hn x d)
  have h : T.Nodup := List.Sublist.nodup List.filter_sublist (indices n)
  have nd := Check.nodupBy (f:=shift hn d) h (by
    intro i _ j _ eq
    have := congrArg (shift hn (n-d%n)) eq
    simpa only [shift_cancel] using this)
  have t : T.map (shift hn d) ⊆ (List.finRange n).filter x := by
    intro a m
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp m
    exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp v).2⟩
  have u := sizeBound nd t
  rw [List.length_map] at u
  exact u

theorem unrot (hn : 0<n) (x : Word n) (d : Nat) :
    rot hn (rot hn x d) (n-d%n)=x := by
  rw [rot_add,←rot_red,←Nat.mod_add_mod]
  have := Nat.mod_lt d hn
  rw [show d%n+(n-d%n)=n by omega,Nat.mod_self,rot_nil]

theorem wt_rot (hn : 0<n) (x : Word n) (d : Nat) :
    weight (rot hn x d)=weight x := by
  apply Nat.le_antisymm (wt_le _)
  have g := wt_le (hn:=hn) (x:=rot hn x d) (n-d%n)
  rwa [unrot] at g

theorem wt_eq (h : rep hn x = rep hn y) : weight x=weight y := by
  obtain ⟨d,_,rfl⟩ := rep_rel h
  exact (wt_rot _ _ _).symm

def Free (hn : 0<n) (x : Word n) := ∀ d, d<n → rot hn x d=x → d=0

theorem primeFree (hp : Prime n) (lo : 1≤r) (u : band r x) : Free hn x := by
  intro d l e
  obtain ⟨k,g⟩ := Per.root (periodic hn x) hn
  have h := g.dvd (periodic hn x)
  rcases hp.2 k h with h|h
  · subst k
    have same : ∀ i, stream hn x i=stream hn x 0 := by
      intro i
      simpa [Nat.mod_one] using (g.2.1.bit i).symm
    have all : x = fun _ => stream hn x 0 := by
      funext i
      simpa [stream,Nat.mod_eq_of_lt i.isLt] using same i.val
    generalize stream hn x 0=z at all
    rw [all] at u
    unfold band weight at u
    cases z
    · rw [List.filter_eq_nil_iff.mpr (by simp)] at u; simp at u;omega
    · rw [List.filter_eq_self.mpr (by simp),List.length_finRange] at u;omega
  · have q := (fixed_iff (hn:=hn) (a:=x) d).mp e
    by_cases z : d=0
    · exact z
    have := g.2.2 d (by omega) q
    omega

def changeBit (x : Word n) (i : Fin n) : Word n :=
  fun j => if j=i then !x j else x j

theorem bitEdge (hn : 0<n) (x : Word n) (i : Fin n) :
    Edge (stream hn x) (stream hn (changeBit x i)) n := by
  refine ⟨i.val,i.isLt,?_,?_⟩
  · simp [stream,changeBit,Nat.mod_eq_of_lt i.isLt]
  intro j lj ne
  have z : (⟨j,lj⟩ : Fin n)≠i := fun g => ne (congrArg Fin.val g)
  simp [stream,changeBit,Nat.mod_eq_of_lt lj,z]

theorem bitRecover (h : Edge (stream hn x) (stream hn y) n) :
    ∃ i, changeBit x i=y := by
  obtain ⟨i,l,k,g⟩ := h
  refine ⟨⟨i,l⟩,?_⟩
  funext j
  by_cases e : j.val=i
  · have q : j=⟨i,l⟩ := Fin.ext e
    subst j
    simp [stream,Nat.mod_eq_of_lt l] at k
    simp [changeBit];cases hx : x ⟨i,l⟩ <;> cases hy : y ⟨i,l⟩ <;> simp_all
  simpa [stream,changeBit,Nat.mod_eq_of_lt j.isLt,show j≠(⟨i,l⟩:Fin n) from
    fun w => e (congrArg Fin.val w)] using g j.val j.isLt e


theorem changeWeight (x : Word n) (i : Fin n) :
    (x i=true → weight (changeBit x i)+1=weight x) ∧
    (x i=false → weight x+1=weight (changeBit x i)) := by
  have per := List.perm_cons_erase (List.mem_finRange i)
  have eq : ((List.finRange n).erase i).filter (changeBit x i) =
      ((List.finRange n).erase i).filter x := by
    apply List.filter_congr
    intro j m
    have ne : j≠i := fun h => (List.nodup_cons.mp (per.nodup_iff.mp (indices n))).1 (h ▸ m)
    simp [changeBit,ne]
  unfold weight
  rw [(per.filter (changeBit x i)).length_eq,(per.filter x).length_eq,List.filter_cons,
    List.filter_cons,eq]
  cases t : x i <;> simp [changeBit,t]

theorem uniqueBit (x : Word n) {i j : Fin n} (e : changeBit x i=changeBit x j) :
    i=j := by
  by_cases h : i=j
  · exact h
  have := congrFun e i
  simp [changeBit,h] at this

theorem freeRot {i j : Nat} (free : Free hn x) (hi : i<n) (hj : j<n)
    (e : rot hn x i=rot hn x j) : i=j := by
  have h := congrArg (fun a => rot hn a (n-j%n)) e
  change rot hn (rot hn x i) _ = rot hn (rot hn x j) _ at h
  rw [unrot,rot_add,←rot_red,Nat.mod_eq_of_lt hj] at h
  have g := free _ (Nat.mod_lt _ hn) h
  by_cases le : i<j
  · rw [Nat.mod_eq_of_lt (by omega)] at g;omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at g;omega

noncomputable section
open Classical
def hits (hn : 0<n) (x y : Word n) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (rep hn (changeBit x i)=rep hn y))

theorem memHits {i : Fin n} :
    i ∈ hits hn x y ↔ rep hn (changeBit x i)=rep hn y := by
  simp [hits,List.mem_finRange]

theorem hitsND : (hits hn x y).Nodup :=
  List.Sublist.nodup List.filter_sublist (indices n)

theorem hitEdge : 0<(hits hn x y).length ↔ OrbAdj hn x y := by
  constructor
  · intro l
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil (by
      intro e;rw [e] at l;simp at l) (l:=hits hn x y)
    obtain ⟨k,_,h⟩ := rep_rel (memHits.mp m).symm
    exact ⟨0,k,by rw [h,rot_nil];exact bitEdge _ _ _⟩
  intro e
  obtain ⟨d,z⟩ := align e 0
  rw [rot_nil] at z
  obtain ⟨i,h⟩ := bitRecover ((Check.oneEdge n).2 z)
  have m : i ∈ hits hn x y := memHits.mpr (by rw [h,rep_rot])
  exact List.length_pos_of_mem m

theorem hit_le (hf : Free hn x) : (hits hn x y).length ≤ (hits hn y x).length := by
  have choose (i : Fin n) : ∃ j, i ∈ hits hn x y →
      j ∈ hits hn y x ∧ ∃ d, d<n ∧ rot hn (changeBit x i) d=y ∧ rot hn x d=changeBit y j := by
    by_cases m : i ∈ hits hn x y
    · obtain ⟨d,l,h⟩ := rep_rel (memHits.mp m)
      have a := rotate_one (periodic hn _) (periodic hn _) (bitEdge hn x i) d
      rw [←stream_rot,←stream_rot,h] at a
      obtain ⟨k,b,t,s⟩ := a
      obtain ⟨j,v⟩ := bitRecover (hn:=hn) (x:=y) (y:=rot hn x d)
        ⟨k,b,Ne.symm t,fun w r u => (s w r u).symm⟩
      exact ⟨j,fun _ => ⟨memHits.mpr (by rw [v,rep_rot]),d,l,h,v.symm⟩⟩
    exact ⟨i,fun g => False.elim (m g)⟩
  let f (i : Fin n) := Classical.choose (choose i)
  have nd : ((hits hn x y).map f).Nodup := by
    apply Check.nodupBy hitsND
    intro i mi j mj e
    obtain ⟨_,d,l,h,g⟩ := Classical.choose_spec (choose i) mi
    obtain ⟨_,d',l',h',g'⟩ := Classical.choose_spec (choose j) mj
    change rot hn x d=changeBit y (f i) at g
    rw [e] at g
    have same := freeRot hf l l' (g.trans g'.symm)
    subst d'
    have q := congrArg (fun v => rot hn v (n-d%n)) (h.trans h'.symm)
    simp only [unrot] at q
    exact uniqueBit _ q
  have su : (hits hn x y).map f ⊆ hits hn y x := by
    intro j m
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
    exact (Classical.choose_spec (choose i) h).1
  have q := sizeBound nd su
  rwa [List.length_map] at q

theorem hitSym (f : Free hn x) (g : Free hn y) :
    (hits hn x y).length=(hits hn y x).length := Nat.le_antisymm (hit_le f) (hit_le g)


open Orbit.Rotation
def marker (z : Bool) (t : Bool) : Int := if t=z then 0 else 1

theorem hitCap (hf : Free hn x) : (hits hn x y).length ≤ 2 := by
  by_cases g : hits hn x y=[]
  · simp [g]
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil _ g
  let u (i : Fin n) := marker (x a) (x i)
  have lift (b : Fin n) (h : x b=x a) (i : Fin n) :
      u i + pulse b i=marker (x a) (changeBit x b i) := by
    by_cases t : i=b
    · subst i;cases q : x a <;> simp [u,marker,changeBit,pulse,h,q]
    simp [pulse,t,changeBit,u]
  have same (b : Fin n) (m : b∈hits hn x y) : ∃ d : Fin n, Moves u (fun i => i+d) a b := by
    have e := (memHits.mp ma).trans (memHits.mp m).symm
    have eq : x b=x a := by
      have l := wt_eq e
      have v := changeWeight x a
      have t := changeWeight x b
      cases ha : x a <;> cases hb : x b <;> simp [ha,hb] at v t ⊢ <;> omega
    obtain ⟨d,l,h⟩ := rep_rel e
    refine ⟨⟨d,l⟩,fun i => ?_⟩
    rw [lift a rfl,lift b eq,←h]
    simp only [rot,Fin.add_def,Nat.add_comm i.val]
  let z : Fin n := ⟨0,hn⟩
  have stab (d : Fin n) (h : ∀ i, u (i+d)=u i) : d ∈ [z] := by
    have e : rot hn x d.val=x := by
      funext i
      have v := h i
      change marker (x a) (x (i+d))=marker (x a) (x i) at v
      change x ⟨(d.val+i.val)%n,_⟩=x i
      simp only [Nat.add_comm d.val i.val]
      change x (i+d)=x i
      cases q : x a <;> cases t : x (i+d) <;> cases s : x i <;> simp [marker,q,t,s] at v ⊢
    exact List.mem_singleton.mpr (Fin.ext (hf _ d.isLt e))
  exact extensionBound hitsND same stab

end
end BandFlow
