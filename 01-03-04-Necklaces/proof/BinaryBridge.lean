import PropertyS
import CornerTour

/-! Convert DD.propertyS to the guarded edge relation used by the alphabet induction.
The elementary distance lemma below is repeated from Terminals.lean. -/
namespace DD
private theorem realEdgeOf {x y : W} {d : Nat} (h : dist x y d=1) : Edge x y d := by
  have zero : ∀ k, dist x y k=0 → ∀ i, i<k → x i=y i := by
    intro k
    induction k with
    | zero => intros;omega
    | succ k ih =>
      intro g i le
      rw [dist] at g
      split at g
      · by_cases u : i=k
        · subst i; assumption
        exact ih (by omega) i (by omega)
      omega
  induction d with
  | zero => simp [dist] at h
  | succ d ih =>
    rw [dist] at h
    split at h
    · obtain ⟨j,b,p,r⟩ := ih (by omega)
      refine ⟨j,by omega,p,?_⟩
      intro i g t
      by_cases u : i=d
      · subst i; assumption
      exact r i (by omega) t
    exact ⟨d,by omega,by assumption,fun i a g => zero d (by omega) i (by omega)⟩

end DD
namespace W1
open Classical
variable {n q : Nat} {x y : W n}
def MonoSupport (G : Wheel n) (x : W n) :=
  ∀ i j, x i≠0 → x j≠0 → ∃ b, G.Fix x b ∧ G.p b i=j

theorem transFull (hn : 0<n) (o : n%2=1) (i j : Fin n) : (full hn o).Orb i j := by
  refine ⟨n-i.val+j.val,Fin.ext ?_⟩
  change (n-i.val+j.val+i.val)%n=j.val
  rw [show n-i.val+j.val+i.val=n+j.val by omega,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]

theorem Road.fromWalk {I : Type} {E : I → I → Prop} {x y : I} {l : List I}
    (w : DD.Walk E (x::l++[y])) : Road E x y (x::l++[y]) := by
  induction l generalizing x with
  | nil => exact .cons (w x y [] [] rfl) (.one y)
  | cons z l ih =>
    exact .cons (w x z [] _ rfl) (ih (fun a b u v h => w a b (x::u) v (by simp [h])))

theorem binary (hn : 0<n) (o : n%2=1) :
    Tour (Valid (U n) 1) (full hn o).R
      (fun x y => Rise x y ∧ (MonoSupport (full hn o) x → Up x y)) (K 0) (K 1) := by
  let G := full hn o
  let f := fun (a : DD.Word n) i => (a i).toNat
  let R := fun a b => G.R (f a) (f b)
  let E := fun a b => Rise (f a) (f b) ∧ (MonoSupport G (f a) → Up (f a) (f b))
  let z : DD.Word n := fun _ => false
  let t : DD.Word n := fun _ => true
  obtain ⟨l,code,_,S,_⟩ := DD.propertyS hn o
  let m := z::l++[t]
  have nd : m.Nodup := code.1
  have unique : ∀ a ∈ m, ∀ b ∈ m, R a b → a=b := by
    rintro a ma b mb ⟨k,g⟩
    obtain ⟨c,_,_,u⟩ := code.2.1 b
    have e : DD.rot hn b k=a := by
      funext i
      have e' : (a i).toNat=(DD.rot hn b k i).toNat := g i
      cases h : a i <;> cases h' : DD.rot hn b k i <;> simp [h,h'] at e' ⊢
    exact (u a ma (k%n) (Nat.mod_lt _ hn) (by rw [DD.rot_red,e])).trans (u b mb 0 hn DD.rot_nil).symm
  have core : Tour (fun _ => True) R E z t := by
    refine ⟨m,Road.fromWalk ?_,fun _ _ => trivial,
      nd.imp_of_mem (fun a b ne g => ne (unique _ a _ b g)),?_⟩
    · intro a b u v eq
      obtain ⟨i,hi,ne,rest⟩ := DD.realEdgeOf (code.2.2 _ _ _ _ eq)
      let k : Fin n := ⟨i,hi⟩
      have neq : a k≠b k := by
        rw [←DD.streamAt (hn:=hn) a k,←DD.streamAt (hn:=hn) b]; exact ne
      have same : ∀ j, j≠k → f a j=f b j := by
        intro j h
        have h' := rest j.val j.isLt (fun e => h (Fin.ext e))
        rw [DD.streamAt,DD.streamAt] at h'
        simp [f,h']
      by_cases h : a k=false
      · have g : b k=true := by cases e : b k <;> simp [e,h] at neq ⊢
        have up : Up (f a) (f b) := ⟨k,by simp [f,h,g],same⟩
        exact ⟨⟨.inl up,fun _ => up⟩,fun _ => up⟩
      have ha : a k=true := by cases e : a k <;> simp [e] at h ⊢
      have hb : b k=false := Bool.eq_false_iff.mpr (fun e => neq (ha.trans e.symm))
      have notT : a≠t := by
        intro e
        have q : (u++a::b::v).Nodup := eq ▸ code.1
        have r : t∈b::v := by
          have rev : t::(z::l).reverse = (b::v).reverse ++ [a] ++ u.reverse := by simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc,z,t] using congrArg List.reverse eq
          have mem : t∈(b::v).reverse := by
            generalize hh : (b::v).reverse=ll at rev ⊢
            cases ll with
            | nil => simp at hh
            | cons d m => exact List.mem_cons.mpr (.inl (List.cons.inj rev).1)
          exact List.mem_reverse.mp mem
        exact (List.nodup_cons.mp (List.nodup_append.mp q).2.1).1 (e.symm ▸ r)
      have notZ : b≠z := by
        intro e
        cases u with
        | nil =>
          have g : z=a := (List.cons.inj eq).1
          rw [←g] at ha; contradiction
        | cons c u =>
          have g : z=c := (List.cons.inj eq).1
          have q := code.1
          rw [eq,←g,e] at q
          simp at q
      have down : Up (f b) (f a) := ⟨k,by simp [f,ha,hb],fun j e => (same j e).symm⟩
      refine ⟨⟨.inr down,?_⟩,?_⟩
      · rintro (r|r)
        · apply False.elim; apply notT; funext j
          have w := r j k
          cases e : a j <;> simp [f,e,ha,t] at *
        apply False.elim;apply notZ;funext j
        have w := r j k
        cases e : b j <;> simp [f,e,hb,z] at *
      intro mono
      have one : DD.SupportOrbit hn a := by
        intro i j ai aj
        obtain ⟨d,g,r⟩ := mono i j (by simp [f,ai]) (by simp [f,aj])
        refine ⟨d,?_,?_⟩
        · funext l
          have h' : (DD.rot hn a d l).toNat=(a l).toNat := g l
          cases e : DD.rot hn a d l <;> cases e' : a l <;> simp [e,e'] at h' ⊢
        change (i.val+d)%n=j.val
        rw [Nat.add_comm];exact congrArg Fin.val r
      have off : ∃ j, a j=false := by
        apply byContradiction;intro c;apply notT;funext j
        cases e : a j
        · exact (c ⟨j,e⟩).elim
        rfl
      obtain ⟨j,aj,bj,w⟩ := S _ _ _ _ eq ⟨k,ha⟩ off one
      exact ⟨j,by simp [f,aj,bj],fun l h => by simp [f,w l h]⟩
    intro w _
    obtain ⟨b,g,⟨i,_,e⟩,_⟩ := code.2.1 w
    exact ⟨b,g,G.sym ⟨i,fun j => by rw [←e];rfl⟩⟩
  apply core.map f
  · intro a _ i
    exact ⟨by cases e : a i <;> simp [f,e],fun _ => trivial⟩
  · exact fun _ _ _ _ e => e
  · exact fun _ _ _ _ e => e
  intro w v
  let r : DD.Word n := fun i => decide (w i=1)
  have e : w=f r := by
    funext i
    have := (v i).1
    by_cases h : w i=1
    · simp [f,r,h]
    simp [f,r,show w i=0 by omega]
  exact ⟨r,trivial,fun _ _ h => by rw [e];exact h⟩

theorem binaryBase : OddPath 1 := fun hn o => (binary hn o).weak (fun _ _ e => e.1)
end W1
