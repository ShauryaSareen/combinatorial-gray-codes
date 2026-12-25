import Quotient
open DD Flux BandFlow Spectral Reserve
namespace Ladder
variable {n r : Nat} {hn : 0<n} {A B : List (Word n)} {V : Type}

theorem sumLen (p : Cut V) (L : List V) : Flux.total (val p) L=((L.filter p).length:Int) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [Flux.total,ih]
    cases h : p x <;> simp [h,val] <;> omega

def crossings (p : Cut V) (E : List (Arc V)) := E.filter fun e => p e.1 && !p e.2

theorem capLen (p : Cut V) (E : List (Arc V)) :
    cap p E=((crossings p E).length:Int) := by
  unfold crossings
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [cap,ih]
    cases u : p e.1 <;> cases v : p e.2 <;> simp [Reserve.step,u,v] <;> omega

theorem dim (odd : n%2=1) (sp : Spans hn r (A++B))
    (par : ∀ a∈A,∀ b∈A,weight a%2=weight b%2) : A.length≤B.length := by
  let Q := B.map (fun b (u : Fn n) => sumFlip (extend hn A u) b)
  have l : ∀ q∈Q,lin q := by
    intro q m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    exact sumLin _ _ _
  apply Nat.le_of_not_gt;intro less
  obtain ⟨u,w,⟨x,g⟩,t⟩ := dependent A (List.nodup_append.mp (nodup_map sp.1)).1 Q l
    (by simpa [Q] using less)
  exact g (inject odd sp par u (fun b m => t _ (List.mem_map_of_mem m)) _
    (Classical.byContradiction fun p => g (w x p)))

theorem cuts (odd : n%2=1) (sp : Spans hn r (A++B))
    (par : ∀ a∈A,∀ b∈A,weight a%2=weight b%2)
    (E : List (Arc (Word n)))
    (contains : ∀ a∈A,∀ b∈B,OrbAdj hn a b → (a,b)∈E) (p : Cut (Word n)) :
    diff A B p ≤ cap p E := by
  let Q := (B.filter p).map (fun b (u : Fn n) => sumFlip (extend hn A u) b) ++
    (crossings p E).map (fun e (u : Fn n) => u e.1)
  have l : ∀ q∈Q,lin q := by
    intro q m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
      exact sumLin _ _ _
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    intro c d u v;rfl
  apply Int.le_of_not_gt;intro less
  have nd : (A.filter p).Nodup := List.filter_sublist.nodup (List.nodup_append.mp (nodup_map sp.1)).1
  obtain ⟨u,w,⟨x,g⟩,t⟩ := dependent _ nd Q l (by
    rw [capLen,diff,sumLen,sumLen] at less
    simp only [Q,List.length_append,List.length_map];omega)
  have mem (a) (z : u a≠0) : a∈A ∧ p a := List.mem_filter.mp
    (Classical.byContradiction fun j => z (w a j))
  apply g
  apply inject odd sp par u _ _ (mem x g).1
  intro b m
  by_cases q : p b
  · exact t _ (List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,q⟩))))
  unfold sumFlip
  rw [←totalZero (List.finRange n)]
  apply total_eq
  intro i _
  apply Classical.byContradiction;intro ne
  obtain ⟨a,ma,eq,z⟩ := from_extend ne
  have e : OrbAdj hn b a := hitEdge.mp
    (List.length_pos_of_mem ((memHits (i:=i)).mpr eq))
  have edge := contains _ ma _ m (OrbAdj.symm _ _ e)
  have cr : (a,b) ∈ crossings p E := List.mem_filter.mpr ⟨edge,by simp [q,(mem _ z).2]⟩
  exact z (t _ (List.mem_append.mpr (.inr (List.mem_map_of_mem cr))))

def Matches (A B : List V) (G : V → V → Prop) (F : List (Arc V)) :=
  (F.map Prod.fst).Perm A ∧ (F.map Prod.snd).Perm B ∧ ∀ e∈F,G e.1 e.2

theorem decode {A B : List V} {F : List (Arc V)} (ns : (A++B).Nodup)
    (bp : ∀ e ∈ F, e.1∈A ∧ e.2∈B) (dem : ∀ p, net p F=diff A B p) :
    (F.map Prod.fst).Perm A ∧ (F.map Prod.snd).Perm B := by
  classical
  have dis := (List.nodup_append.mp ns).2.2
  have h (v : V) : (F.map Prod.fst).count v=A.count v ∧
      (F.map Prod.snd).count v=B.count v := by
    let p : Cut V := fun u => decide (u=v)
    have k := (netDef p F).2.symm.trans (dem p)
    have eq : val p=fun u => if u=v then 1 else 0 := by funext; simp [p,val]
    simp only [diff,eq,delta] at k
    by_cases a : v∈A
    · have b : v∉B := fun m => dis _ a _ m rfl
      have f : v ∉ F.map Prod.snd := by
        intro w
        obtain ⟨_,m,rfl⟩ := List.mem_map.mp w
        exact b (bp _ m).2
      have := mt List.count_pos_iff.mp f
      have := mt List.count_pos_iff.mp b
      omega
    · have f : v ∉ F.map Prod.fst := by
        intro w
        obtain ⟨_,m,rfl⟩ := List.mem_map.mp w
        exact a (bp _ m).1
      have := mt List.count_pos_iff.mp f
      have := mt List.count_pos_iff.mp a
      omega
  exact ⟨List.perm_iff_count.mpr fun v => (h v).1,List.perm_iff_count.mpr fun v => (h v).2⟩

theorem matching (odd : n%2=1) (sp : Spans hn r (A++B))
    (l : ∀ a∈A, weight a%2=0) (u : ∀ b∈B, weight b%2=1) :
    ∃ F, Matches A B (OrbAdj hn) F := by
  classical
  have par : ∀ a∈A,∀ b∈A,weight a%2=weight b%2 :=
    fun a h b t => (l a h).trans (l b t).symm
  have swapped : Spans hn r (B++A) := by
    have p : (B++A).Perm (A++B) := List.perm_append_comm
    have q := p.map (rep hn)
    exact ⟨q.nodup_iff.mpr sp.1,fun x m => sp.2.1 x (p.subset m),
      fun x h => q.mem_iff.mpr (sp.2.2 x h)⟩
  have same := Nat.le_antisymm (dim odd sp par) (dim odd swapped
    (fun a h b t => (u a h).trans (u b t).symm))
  let E := (A.flatMap fun a => B.map fun b => (a,b)).filter fun e => decide (OrbAdj hn e.1 e.2)
  have em (a b) : (a,b)∈E ↔ a∈A ∧ b∈B ∧ OrbAdj hn a b := by simp [E,and_assoc]
  have md : Modular (diff A B) := by
    have z := balanceMod same
    exact ⟨fun p q => by have := z.1 p q;simp only at this;omega,fun p => by have := z.2 p;simp only at this;omega⟩
  obtain ⟨F,t,h⟩ := chooseArcs md (cuts odd sp par E
    (fun a m b k e => (em a b).mpr ⟨m,k,e⟩))
  have ends (e) (m : e∈F) := (em e.1 e.2).mp (t.subset m)
  obtain ⟨v,w⟩ := decode (nodup_map sp.1) (fun e m => ⟨(ends e m).1,(ends e m).2.1⟩) h
  exact ⟨F,v,w,fun e m => (ends _ m).2.2⟩

theorem allBands (hn : 0<n) (odd : n%2=1) (r : Nat) :
    ∃ A B F, Spans hn r (A++B) ∧ Matches A B (OrbAdj hn) F := by
  obtain ⟨A,B,s,l,u⟩ := parts hn r
  obtain ⟨F,h⟩ := matching odd s l u
  exact ⟨A,B,F,s,h⟩
end Ladder
#print axioms Ladder.allBands
