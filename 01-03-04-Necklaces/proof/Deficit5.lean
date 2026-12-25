import Deficit4
/-! Counting the deleted edges against the chain ends. -/
open DD Flux
open DD.Blocks (tag Safe)
open Opus03 (Valid strm tagL better)
namespace Board4
open Classical
variable {n mm : Nat} {hn : 0<n} {Q P : List (Word n)}

macro "vv4" : tactic => `(tactic| (refine ⟨?_,?_,?_,?_⟩ <;> simp [Opus03.Order.Pos] <;> omega))
theorem val_za (n17 : 17≤n) (o : n=2*mm+1) {x : Nat} (l : x+1≤mm) : Valid n (za n x) := by
  unfold za; split
  · vv4
  split
  · vv4
  · vv4
theorem val_zg (n17 : 17≤n) (o : n=2*mm+1) {x : Nat} (l : x+1≤mm) (x1 : x≠1) : Valid n (zg n x) := by
  unfold zg; split
  · vv4
  split
  · vv4
  split
  · vv4
  split
  · vv4
  · vv4
theorem val_tp (n17 : 17≤n) (o : n=2*mm+1) {x : Nat} (l : x+1≤mm) : Valid n (tp n x) := by
  unfold tp; split
  · vv4
  split
  · vv4
  · vv4
theorem val_dele (n17 : 17≤n) (o : n=2*mm+1) {e : Z×Z} (m : e∈dele n mm) : Valid n e.1 ∧ Valid n e.2 := by
  have hn : 0<n := by omega
  rcases mem_dele.mp m with rfl|⟨i,l,rfl⟩|⟨i,l,rfl⟩|⟨x,l,rfl⟩|⟨x,l,x1,rfl⟩
  · exact ⟨(saf_wc (c:=0) (hn:=hn) n17 o (by omega)).1,(w_sigma n mm hn n17 o).1⟩
  · exact ⟨(saf_wc (hn:=hn) n17 o (by omega)).1,(saf_xm' (hn:=hn) n17 o (by omega)).1⟩
  · exact ⟨(saf_wc (hn:=hn) n17 o (by omega)).1,(saf_xp (hn:=hn) n17 o (by omega) (by omega)).1⟩
  · exact ⟨val_tp n17 o l,val_za n17 o l⟩
  · exact ⟨val_tp n17 o l,val_zg n17 o l x1⟩

theorem nodup_map_of {α β : Type} (f : α → β) {l : List α} (nd : l.Nodup) (inj : ∀ a∈l, ∀ b∈l, f a=f b → a=b) :
    (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {a b} ma mb ne e => ne (inj a ma b mb e)) nd

theorem dele_nodup (n17 : 17≤n) (o : n=2*mm+1) : (dele n mm).Nodup := by
  have wi : ∀ i j, i<mm-1 → j<mm-1 → wc n (i+1)=wc n (j+1) → i=j := by
    intro i j a b e; unfold wc at e; rw [if_neg (by omega),if_neg (by omega)] at e; simp at e; omega
  have ti : ∀ i j, i<mm → j<mm → tp n i=tp n j → i=j := by
    intro i j a b e; unfold tp at e
    split at e <;> split at e <;> (try split at e) <;> (try split at e) <;> simp at e <;> omega
  have wt : ∀ i j, i<mm → j<mm → wc n i≠tp n j := by
    intro i j a b e; unfold wc tp at e
    split at e <;> split at e <;> (try split at e) <;> simp at e <;> omega
  unfold dele
  rw [List.nodup_cons]
  constructor
  · intro m
    simp only [List.mem_append,List.mem_map,List.mem_filter,List.mem_range,Prod.mk.injEq] at m
    have w0 : ∀ i, wc n (i+1)≠wc n 0 := by intro i e; simp [wc] at e
    rcases m with ⟨i,_,e,_⟩|⟨i,_,e,_⟩|⟨i,l,e,_⟩|⟨i,⟨l,_⟩,e,_⟩
    · exact w0 i e
    · exact w0 i e
    · exact wt 0 i (by omega) l e.symm
    · exact wt 0 i (by omega) l e.symm
  rw [List.nodup_append]
  refine ⟨nodup_map_of _ List.nodup_range ?_,?_,?_⟩
  · intro a ma b mb e; exact wi a b (List.mem_range.mp ma) (List.mem_range.mp mb) (Prod.mk.inj e).1
  · rw [List.nodup_append]
    refine ⟨nodup_map_of _ List.nodup_range ?_,?_,?_⟩
    · intro a ma b mb e; exact wi a b (List.mem_range.mp ma) (List.mem_range.mp mb) (Prod.mk.inj e).1
    · rw [List.nodup_append]
      refine ⟨nodup_map_of _ List.nodup_range ?_,nodup_map_of _ (List.nodup_range.filter _) ?_,?_⟩
      · intro a ma b mb e; exact ti a b (List.mem_range.mp ma) (List.mem_range.mp mb) (Prod.mk.inj e).1
      · intro a ma b mb e
        exact ti a b (List.mem_range.mp (List.mem_filter.mp ma).1) (List.mem_range.mp (List.mem_filter.mp mb).1) (Prod.mk.inj e).1
      · intro a ma b mb e
        subst e
        simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq] at ma mb
        obtain ⟨i,li,rfl⟩ := ma
        obtain ⟨j,⟨lj,j1⟩,e⟩ := mb
        obtain ⟨e1,e2⟩ := Prod.mk.inj e
        have := ti _ _ lj li e1
        subst this
        unfold za zg at e2
        split at e2 <;> (try split at e2) <;> (try split at e2) <;> (try split at e2) <;> (try split at e2) <;> simp at e2 <;> omega
    · intro a ma b mb e
      subst e
      simp only [List.mem_append,List.mem_map,List.mem_filter,List.mem_range] at ma mb
      obtain ⟨i,li,rfl⟩ := ma
      rcases mb with ⟨j,lj,e⟩|⟨j,⟨lj,_⟩,e⟩ <;> exact wt (i+1) j (by omega) lj (Prod.mk.inj e).1.symm
  · intro a ma b mb e
    subst e
    simp only [List.mem_append,List.mem_map,List.mem_filter,List.mem_range] at ma mb
    obtain ⟨i,li,rfl⟩ := ma
    rcases mb with ⟨j,lj,e⟩|⟨j,lj,e⟩|⟨j,⟨lj,_⟩,e⟩
    · have := (Prod.mk.inj e).2
      unfold xm' xp sigma xm at this; split at this <;> simp at this
    · exact wt (i+1) j (by omega) lj (Prod.mk.inj e).1.symm
    · exact wt (i+1) j (by omega) lj (Prod.mk.inj e).1.symm

/-- outside end first -/
noncomputable def outer (e : Word n × Word n) : Word n × Word n := if band 3 e.1 then (e.2,e.1) else e

theorem crossing_perm (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P) :
    ((crossing P).map outer).Perm ((dele n mm).map fun e => (zw n e.1,zw n e.2)) := by
  have nd := nodupP pr
  refine perm_of_mem (nodup_turn nd outer _ (fun e => by unfold outer; split <;> simp))
    (nodup_map_of _ (dele_nodup n17 o) ?_) ?_
  · intro a ma b mb e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have va := val_dele n17 o ma; have vb := val_dele n17 o mb
    exact Prod.ext (zw_inj hn va.1 vb.1 e1) (zw_inj hn va.2 vb.2 e2)
  intro e
  rw [List.mem_map,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,m,rfl⟩
    obtain ⟨m,k⟩ := List.mem_filter.mp m
    have k : (band 3 a ∧ ¬band 3 b) ∨ (¬band 3 a ∧ band 3 b) := of_decide_eq_true k
    have l := mem_pairs.mp m
    rcases k with ⟨x,y⟩|⟨x,y⟩
    · obtain ⟨f,mf,f1,f2⟩ := dele_all pr n17 o exc (.inr l) y x
      exact ⟨f,mf,by simp [outer,x,f1,f2]⟩
    · obtain ⟨f,mf,f1,f2⟩ := dele_all pr n17 o exc (.inl l) x y
      exact ⟨f,mf,by simp [outer,x,f1,f2]⟩
  · rintro ⟨f,mf,rfl⟩
    obtain ⟨nr,b1,b2⟩ := dele_ok pr n17 o exc mf
    rcases nr with l|l
    · exact ⟨(zw n f.1,zw n f.2),List.mem_filter.mpr ⟨mem_pairs.mpr l,decide_eq_true (.inr ⟨b1,b2⟩)⟩,by simp [outer,b1]⟩
    · exact ⟨(zw n f.2,zw n f.1),List.mem_filter.mpr ⟨mem_pairs.mpr l,decide_eq_true (.inl ⟨b2,b1⟩)⟩,by simp [outer,b2]⟩

theorem range_split (k j : Nat) (h : k≤j) : List.range j = List.range k ++ (List.range (j-k)).map (k+·) := by
  rw [←List.range_add,Nat.add_sub_of_le h]

/-- band ends of the deleted edges = chain ends -/
theorem ends_perm (n17 : 17≤n) (o : n=2*mm+1) :
    ((dele n mm).map Prod.snd).Perm (((chains n).map Chain.src) ++ ((chains n).map Chain.sink)) := by
  have hm : m n = mm := by unfold m; omega
  rw [List.perm_iff_count]; intro v
  unfold dele chains
  rw [hm]
  simp only [List.map_cons,List.map_append,List.map_map,List.count_cons,List.count_append]
  have e1 : (List.range (mm-1)).map (Prod.snd ∘ fun i => (wc n (i+1),xm' n i))
      = sigma n :: (List.range (mm-2)).map (Chain.src ∘ fun i => t2 n (i+1)) := by
    rw [show mm-1=(mm-2)+1 by omega,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map]
    congr 1
  have e2 : (List.range (mm-1)).map (Prod.snd ∘ fun i => (wc n (i+1),xp n (i+1)))
      = (List.range (mm-1)).map (Chain.src ∘ fun i => t1 n (i+1)) := rfl
  have e3 : (List.range mm).map (Prod.snd ∘ fun x => (tp n x,za n x))
      = [za n 0,za n 1,za n 2] ++ (List.range (mm-3)).map (fun i => za n (3+i)) := by
    rw [range_split 3 mm (by omega),List.map_append,List.map_map]; rfl
  have e4 : ((List.range mm).filter (fun x => x≠1)).map (Prod.snd ∘ fun x => (tp n x,zg n x))
      = [zg n 0,zg n 2,zg n 3,zg n 4,zg n 5] ++ (List.range (mm-6)).map (fun i => zg n (6+i)) := by
    rw [range_split 6 mm (by omega),List.filter_append,List.map_append]
    have : ((List.range (mm-6)).map (6+·)).filter (fun x => x≠1) = (List.range (mm-6)).map (6+·) := by
      rw [List.filter_eq_self]; intro a m; obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      exact decide_eq_true (by omega)
    rw [this,List.map_map]; rfl
  have e5 : (List.range (mm-2)).map (Chain.sink ∘ fun i => t2 n (i+1))
      = [za n 1] ++ (List.range (mm-3)).map (fun i => za n (3+i)) := by
    rw [range_split 1 (mm-2) (by omega),List.map_append,List.map_map,show mm-2-1=mm-3 by omega]
    congr 1
    apply List.map_congr_left; intro i _
    show (t2 n (1+i+1)).sink = _
    simp only [t2]; rw [if_neg (by omega)]; congr 1; omega
  have e6 : (List.range (mm-1)).map (Chain.sink ∘ fun i => t1 n (i+1))
      = [zg n 5,zg n 0,za n 2,zg n 4,zg n 3] ++ (List.range (mm-6)).map (fun i => zg n (6+i)) := by
    rw [range_split 5 (mm-1) (by omega),List.map_append,List.map_map,show mm-1-5=mm-6 by omega]
    congr 1
    apply List.map_congr_left; intro i _
    show (t1 n (5+i+1)).sink = _
    simp only [t1]; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]; congr 1; omega
  rw [e1,e2,e3,e4,e5,e6]
  simp only [List.count_append,List.count_cons,List.count_nil,s0,s1]
  omega

theorem deficit_ok (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1) (exc : ∀ x, n=3*(x+1) → Chain5 n x P) :
    ∀ v, band 3 v → inc v (crossing P) =
      (((chains n).map fun c => zw n c.src) ++ ((chains n).map fun c => zw n c.sink)).count v := by
  intro v b
  rw [←inc_turn v outer (fun e => by unfold outer; split <;> simp),inc_perm v (crossing_perm pr n17 o exc)]
  have z : (((dele n mm).map fun e => (zw n e.1,zw n e.2)).map Prod.fst).count v=0 := by
    rw [List.count_eq_zero]; intro q
    simp only [List.map_map,List.mem_map] at q
    obtain ⟨e,me,rfl⟩ := q
    exact (dele_ok pr n17 o exc me).2.1 b
  rw [inc,z,Nat.zero_add]
  have := ((ends_perm (mm:=mm) n17 o).map (zw n)).count_eq v
  simp only [List.map_append,List.map_map] at this ⊢
  exact this
end Board4
