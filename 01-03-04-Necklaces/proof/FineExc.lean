import FineTrace
import Exc4
/-! F1-05. The path used by the r = 3 proof, with every consecutive pair a `FineAdj` pair. -/
namespace Opus05
open DD DD.Blocks DD.Blocks.Repair Opus01 Board4
variable {x : Nat} {w : W}
theorem plain {n : Nat} {hn : 0<n} {a b : Word n} (h : FineAdj hn a b) : OrbAdj hn a b := by
  obtain ⟨i,j,h⟩ := h;exact ⟨i,j,h.1⟩

/-- `jointTrace` with the kind of every step kept. -/
theorem fineJointTrace (h : 6≤x) (ev : x%2=0) :
    ∃ D Q P pre s1 post, Joint x D Q P pre s1 post ∧ Walk (FineAdj (pos3 x)) P := by
  obtain ⟨D,ρ⟩ := ring_exists h ev
  have cu := cCAA ρ
  have cv := cCBA ρ
  rw [←isCAA ρ] at cu
  rw [←isCBA ρ] at cv
  obtain ⟨pre,s1,s2,post,t,a,b,T,Sp,Z,pm,I1,I2⟩ := DD.Steps.Repair.traceThree (n:=(x+1)*(2+1)) D (pos3 x) (by omega) cu cv
  obtain ⟨ord,e1,e2,e3,e4,e5,e6,mem⟩ := T
  have two : s2=[en x (wABA x),en x (wAAA x)] := by
    rw [isABA ρ,tag_cz (pos3 x) (vABA h)] at e4
    rw [isAAA ρ,tag_cz (pos3 x) (vAAA h)] at e5
    apply two_of _ e4 e5
    · intro e
      have := zw_inj (pos3 x) (vABA h) (vAAA h) e
      simp [wABA,wAAA] at this
    · intro z zm
      have zq : z∈pre++s1++s2++post := by simp [zm]
      have sm := (ord.1 z).mp zq
      by_cases za : z=en x (wABA x)
      · exact Or.inl za
      right
      have nz : Nonzero (stream (pos3 x) z) := by
        apply Classical.byContradiction;intro q
        have zero : ∀ i, stream (pos3 x) z i=false := fun i => Bool.eq_false_iff.mpr fun g => q ⟨i,g⟩
        have pz : ∀ i, P (stream (pos3 x) z) i=false := by
          intro i;induction i with
          | zero => rfl
          | succ i ih => rw [P,ih,zero];rfl
        have vz : ∀ i, value (stream (pos3 x) z) i=0 := by
          intro i;induction i with
          | zero => rfl
          | succ i ih => simp [value,ih,pz]
        obtain ⟨l,e⟩ := e4
        have o2 := (List.pairwise_append.mp (List.pairwise_append.mp ord.2).1).2.1
        rw [e] at o2 zm
        have := (List.pairwise_cons.mp o2).1 z ((List.mem_cons.mp zm).resolve_left za)
        rw [vz] at this;omega
      have ps := DD.periodic (pos3 x) z
      have bg := sm.top (k:=(x+1)*(2+1)-1) (by rwa [Nat.sub_add_cancel (pos3 x)]) nz
      have pw := ps.rot ((x+1)*(2+1)-1)
      have back := retag (pos3 x) z
      have hd := (mem _ bg pw ⟨0,by
        have := sm.last (k:=(x+1)*(2+1)-1) (by rwa [Nat.sub_add_cancel (pos3 x)]) nz
        simpa [R] using this⟩).mp (by rw [back];exact zm)
      rcases between_iff ρ bg pw hd.1 hd.2 with e|e
      · exact absurd (by rw [←back,e,tag_cz (pos3 x) (vABA h)]) za
      rw [←back,e,tag_cz (pos3 x) (vAAA h)]
    have := orderedNodup ord
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
  subst two
  have e7 : ∃ l, post=en x (wBBB x)::l := by
    obtain ⟨l,e⟩ := e6
    refine ⟨l,e.trans ?_⟩
    rw [isBBB ρ,tag_cz (pos3 x) (vBBB h)]
  rw [isCAA ρ,tag_cz (pos3 x) (vCAA h)] at e1
  rw [isCBA ρ,tag_cz (pos3 x) (vCBA h)] at e2
  rw [isABB ρ,tag_cz (pos3 x) (vABB h)] at e3
  have sp : Spans (pos3 x) 0 (pre++s1++[en x (wABA x),en x (wAAA x)]++post) :=
    ⟨(pm.map _).nodup_iff.mp Sp.1,fun z m => Sp.2.1 z (pm.mem_iff.mpr m),
      fun z v => (pm.map _).mem_iff.mp (Sp.2.2 z v)⟩
  exact ⟨D,pre++s1++[en x (wABA x),en x (wAAA x)]++post,t,pre,s1,post,⟨ρ,⟨ord,sp,pm,⟨a,b,Flux.mono Z (fun _ _ g => plain (g.fine (by omega)))⟩,by rw [keepSafe (n:=(x+1)*(2+1))];exact I2⟩,rfl,e1,e2,e3,e7,by simpa using I1⟩,fun u v s t e => (Z.walk u v s t e).fine (by omega)⟩
end Opus05
namespace Board4
open DD Flux
/-- One path for both uses, for every odd `n ≥ 17`, with Property S along the path. -/
theorem fine_path_exists {n : Nat} (hn : 0<n) (n17 : 17≤n) (odd : n%2=1) :
    ∃ Q P, Prot hn Q P ∧ (∀ x, n=3*(x+1) → Chain5 n x P) ∧ Walk (FineAdj hn) P := by
  by_cases t : n%3=0
  · obtain ⟨x,rfl⟩ : ∃ x, n=(x+1)*(2+1) := ⟨n/3-1,by omega⟩
    obtain ⟨D,Q,P,pre,s1,post,J,W⟩ := Opus05.fineJointTrace (x:=x) (by omega) (by omega)
    refine ⟨Q,P,J.prot,fun y e => ?_,W⟩
    have : x=y := by omega
    subst this
    exact J.chain (by omega) (by omega)
  · obtain ⟨Q,P,a,b,O,S,p,r,k⟩ := DD.Steps.repairedSafe hn odd
    exact ⟨Q,P,⟨O,S,p,⟨a,b,mono r (fun _ _ g => Opus05.plain (g.fine odd))⟩,k⟩,fun x e => absurd e (by omega),
      fun u v s t e => (r.walk u v s t e).fine odd⟩
end Board4
#print axioms Board4.fine_path_exists
