import BlockPath

/-! Reduce the active positions by one whole orbit. Inside each fibre use the
stabilizer of the fixed block. Weight parity selects connecting corners. -/
namespace W1
open Classical
noncomputable section
variable {n q : Nat} {A B L : Fin n → Prop} {x y : W n}

theorem splitPlus (L : Fin n → Prop) (w : W n) :
    plus (cut L w) (cut (fun i => ¬L i) w)=w := by
  funext i; by_cases e : L i <;> simp [plus,cut,e]

theorem Wheel.slice (G : Wheel n) (_a : G.Stable A) (l : G.Stable L)
    (c : G.Corner A q x) :
    G.Corner (fun i => A i ∧ ¬L i) q (cut (fun i => ¬L i) x) := by
  refine ⟨?_,fun b i => by simp [cut,l b i,c.2.1 b i],?_⟩
  · intro i
    by_cases e : L i
    · simp [cut,e]
    simpa [cut,e] using c.1 i
  intro i; by_cases e : L i <;> simp [cut,e];exact c.2.2 i

theorem Wheel.splitFib (G : Wheel n) (l : G.Stable L) (u : ∀ i, L i → A i)
    (s : Valid L q x) {z t} (H : Wheel n)
    (incl : ∀ a, ∃ b, G.Fix x b ∧ H.p a=G.p b)
    (surj : ∀ b, G.Fix x b → ∃ a, H.p a=G.p b)
    (tr : Tour (Valid (fun i => A i ∧ ¬L i) q) H.R Step z t) :
    Tour (fun w => Valid A q w ∧ cut L w=x) G.R Step (plus x z) (plus x t) := by
  let B := fun i => A i ∧ ¬L i
  have val : ∀ r, Valid B q r → Valid A q (plus x r) ∧ cut L (plus x r)=x := by
    intro r v
    have g : ∀ i, L i → r i=0 := fun i h => byContradiction (fun ne => ((v i).2 ne).2 h)
    have f : ∀ i, ¬L i → x i=0 := fun i h => byContradiction (fun ne => h ((s i).2 ne))
    constructor
    · intro i
      by_cases e : L i
      · simp only [plus,g _ e,Nat.add_zero]; exact ⟨(s _).1,fun _ => u _ e⟩
      simp only [plus,f _ e,Nat.zero_add]
      exact ⟨(v _).1,fun h => ((v _).2 h).1⟩
    funext i; by_cases e : L i
    · simp [cut,e,plus,g i e]
    simp [cut,e,f i e]
  have rot : ∀ w b i, cut L (fun j => w (G.p b j)) i=cut L w (G.p b i) := by
    intro w b i; simp [cut,l b i]
  apply tr.map (plus x) val
  · rintro r w vr vw ⟨b,e⟩
    have fx : G.Fix x b := by
      intro i
      calc
        _ = cut L (plus x w) (G.p b i) := by rw [(val _ vw).2]
        _ = cut L (plus x r) i := by rw [←rot,←(funext e)]
        _ = x i := by rw [(val _ vr).2]
    obtain ⟨j,ej⟩ := surj b fx
    refine ⟨j,?_⟩
    intro i
    rw [ej]
    have t := e i
    simp only [plus,fx i] at t;omega
  · intro r w _ _ h
    rw [plusComm x r,plusComm x w]
    exact h.plusR _
  rintro w ⟨v,ex⟩
  refine ⟨cut (fun i => ¬L i) w,?_,?_⟩
  · intro i
    by_cases e : L i
    · simp [cut,e]
    simpa [cut,e] using v i
  rintro r _ ⟨a,h⟩
  obtain ⟨b,fb,eq⟩ := incl a
  refine ⟨b,?_⟩
  intro i
  have g := congrFun (splitPlus L w) i
  rw [ex] at g
  rw [←g,plus,plus,fb,h,eq]

theorem Wheel.corners (base : OddPath q) (o : q%2=1) (G : Wheel n) (a : G.Stable A)
    (cx : G.Corner A q x) (cy : G.Corner A q y) (dif : wt x%2≠wt y%2) :
    Tour (Valid A q) G.R Step x y := by
  induction bound : size A using Nat.strongRecOn generalizing G A x y with
  | ind d ih =>
    obtain ⟨i,e⟩ : ∃ i, x i≠y i := by
      apply byContradiction; intro h
      apply dif; rw [show x=y from funext (fun j => byContradiction (fun t => h ⟨j,t⟩))]
    have ai : A i := by
      by_cases g : x i=0
      · exact (cy.1 i).2 (by omega)
      exact (cx.1 i).2 g
    let L := G.Orb i
    let B := fun j => A j ∧ ¬L j
    have li : L i := G.orb i
    have l : G.Stable L := G.stable i
    have u : ∀ j, L j → A j := by rintro j ⟨b,rfl⟩; exact (a _ _).mpr ai
    have ba : G.Stable B := fun b j => by simp [B,a b j,l b j]
    have k : ∀ r, G.Corner A q r → cut L r=mark L (r i) := by
      intro r cr
      funext j
      by_cases t : L j
      · simp only [cut,mark,if_pos t]
        obtain ⟨b,rfl⟩ := t; exact cr.2.1 _ _
      simp [mark,cut,t]
    have b0 : mark L 0=K 0 := by funext j; simp [mark,K]
    have route : Tour (Valid L q) G.R Step (cut L x) (cut L y) := by
      rw [k _ cx,k _ cy]
      have r := G.block i base
      rcases cx.2.2 i with h|h <;> rcases cy.2.2 i with g|g <;> try omega
      · rw [h,g,b0];exact r
      rw [h,g,b0];exact r.rev (fun _ _ => G.sym) (fun _ _ => Or.symm)
    by_cases empty : ∀ j, A j → L j
    · have eq : A=L := funext (fun j => propext ⟨empty j,u j⟩)
      have t : ∀ r, Valid A q r → cut L r=r := by
        intro r v;funext j
        by_cases g : L j
        · simp [cut,g]
        simp [cut,g];exact Eq.symm (byContradiction (fun ne => g (empty j ((v j).2 ne))))
      rw [t _ cx.1,t _ cy.1] at route
      rw [eq];exact route
    obtain ⟨j,bj⟩ : ∃ j, B j := by
      apply byContradiction;intro z;apply empty
      exact fun j aj => byContradiction (fun h => z ⟨j,aj,h⟩)
    let port := fun (p : Nat) (r w : W n) => ∃ z, G.Corner B q z ∧ w=plus r z ∧ wt w%2=p%2
    apply route.expand (cut L) (port (wt x)) (port (wt y))
    · intro w v k
      by_cases h : L k
      · exact ⟨by simpa [cut,h] using (v k).1,fun _ => h⟩
      simp [cut,h]
    · rintro w z _ _ ⟨b,g⟩
      exact ⟨b,fun k => by simp [cut,l b k,g k]⟩
    · exact fun w z v _ => G.align a (f:=cut L) (fun _ b k => by simp [cut,l b k]) w z v
    · exact ⟨_,G.slice a l cx,(splitPlus L x).symm,rfl⟩
    · exact ⟨_,G.slice a l cy,(splitPlus L y).symm,rfl⟩
    · intro r w _ _ e
      obtain ⟨z,v,h⟩ := G.par ba j bj o (wt y+wt r)
      have := wtStep e
      exact ⟨_,_,⟨z,v,rfl,by rw [wPlus];omega⟩,⟨z,v,rfl,by rw [wPlus];omega⟩,e.plusR z⟩
    rintro r _ _ v ⟨z,cz,rfl,hz⟩ ⟨w,cw,rfl,hw⟩
    obtain ⟨H,inc,surj⟩ := G.sub r
    have sm : size B<d := by
      rw [←bound]; exact sizeLt (fun _ h => h.1) i (fun h => h.2 li) ai
    have st : H.Stable B := by
      intro b j; obtain ⟨t,_,f⟩ := inc b;rw [f];exact ba t j
    have c : ∀ f, G.Corner B q f → H.Corner B q f := by
      intro f g
      refine ⟨g.1,?_,g.2.2⟩
      intro b j; obtain ⟨t,_,e⟩ := inc b;rw [e];exact g.2.1 _ _
    rw [wPlus] at hz hw
    exact G.splitFib l u v H inc surj (ih _ sm H st (c _ cz) (c _ cw) (by omega) rfl)
end
end W1
