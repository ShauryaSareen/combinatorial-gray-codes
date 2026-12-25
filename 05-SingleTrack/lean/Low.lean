import Blocks
/-! F1-08. A cell of height at most four together with the chain hanging below it is traversed
    between the two ends of every edge of the cell, with at most one exception. -/
namespace Assemble
open DD RowPair LocalCube RowCell Growth Select
open scoped Classical
variable {m p r s q i j t : Nat} {x y z u v w a b c d e X Y D : W} {A B L T Q C : List W} {nxt : W → W}

structure Chain (m p : Nat) (C : List W) (nxt : W → W) : Prop where
  sys : CellSystem m p C
  up : ∀ c∈C, height m p c≤3 → nxt c∈C ∧ height m p (nxt c)=height m p c+1 ∧
    ∃ U r, RC m p (nxt c) U ∧ r<m ∧ On m p U r ∧ SameCell m p c (jump m p r U)
  inj : ∀ c∈C, ∀ d∈C, height m p c≤3 → height m p c=height m p d → nxt c=nxt d → c=d

noncomputable def rep (m p : Nat) (C : List W) (v : W) : W :=
  if h : ∃ c, c∈C ∧ RC m p c v then Classical.choose h else v

theorem rep_spec (sys : CellSystem m p C) (pv : Per v (m*p)) (h : 0<height m p v) :
    rep m p C v∈C ∧ RC m p (rep m p C v) v := by
  have ex : ∃ c, c∈C ∧ RC m p c v := by
    obtain ⟨c,hc,g⟩ := sys.2.2 v pv h
    exact ⟨c,hc,(sys.1 c hc).1,g⟩
  rw [rep,dif_pos ex]; exact Classical.choose_spec ex

theorem sys_eq (k : Ctx m p) (sys : CellSystem m p C) (hc : c∈C) (hd : d∈C) (h : RC m p c d) : c=d := by
  have pw := sys.2.1
  have sy := (h.symm k).2
  have h := h.2
  clear sys
  induction C with
  | nil => simp at hc
  | cons e C ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp hc with rfl|hc' <;> rcases List.mem_cons.mp hd with e'|hd'
    · exact e'.symm
    · exact False.elim (h.elim (a d hd'))
    · subst e'; exact False.elim (sy.elim (a c hc'))
    exact ih hc' hd' b

theorem rep_unique (k : Ctx m p) (sys : CellSystem m p C) (hc : c∈C) (h : RC m p c v) : rep m p C v=c := by
  obtain ⟨a,b⟩ := rep_spec sys h.right (by rw [←h.height k]; exact (sys.1 c hc).2)
  exact (sys_eq k sys hc a (h.trans k (b.symm k))).symm
theorem rep_mem (k : Ctx m p) (sys : CellSystem m p C) (hc : c∈C) : rep m p C c=c :=
  rep_unique k sys hc (.refl (sys.1 c hc).1)
theorem rep_eq (k : Ctx m p) (sys : CellSystem m p C) (h : RC m p v w) (hv : 0<height m p v) :
    rep m p C v=rep m p C w := by
  obtain ⟨a,b⟩ := rep_spec sys h.1 hv
  exact (rep_unique k sys a (b.trans k h)).symm
theorem rep_rc (k : Ctx m p) (sys : CellSystem m p C) (pv : Per v (m*p)) (pw : Per w (m*p))
    (hv : 0<height m p v) (hw : 0<height m p w) (h : rep m p C v=rep m p C w) : RC m p v w := by
  have a := (rep_spec sys pv hv).2
  rw [h] at a
  exact (a.symm k).trans k (rep_spec sys pw hw).2

def it (nxt : W → W) : Nat → W → W
  | 0,c => c
  | i+1,c => nxt (it nxt i c)

theorem it_spec (h : Chain m p C nxt) (hc : c∈C) : ∀ i, height m p c+i≤4 →
    it nxt i c∈C ∧ height m p (it nxt i c)=height m p c+i := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨hc,rfl⟩
  | succ i ih =>
    intro l
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨p,q,_⟩ := h.up _ a (by omega)
    exact ⟨p,by rw [it,q,b]; omega⟩

/-- w lies in the chain hanging from the cell of X, that cell included -/
def Desc (m p : Nat) (C : List W) (nxt : W → W) (X w : W) : Prop :=
  Per w (m*p) ∧ 0<height m p w ∧ ∃ i, height m p w+i=height m p X ∧ it nxt i (rep m p C w)=rep m p C X

theorem splice {n : Nat} (t : Trail n x T y) (ac : Across a b T) {a' b' : W} (q : Trail n a' Q b')
    (ea : Edge a a' n) (eb : Edge b b' n) (sT : T.Pairwise (fun v w => ¬Rot v w))
    (sQ : Q.Pairwise (fun v w => ¬Rot v w)) (n0 : 0<n) (pQ : ∀ w∈Q, Per w n)
    (cr : ∀ v∈T, ∀ w∈Q, ¬Rot v w ∧ ¬Rot w v) :
    ∃ L e0, Trail n x L y ∧ (∀ w, w∈L ↔ w∈T ∨ w∈Q) ∧ L.Pairwise (fun v w => ¬Rot v w) ∧
      (∀ c d, Occurs c d T → (c,d)≠e0 → Occurs c d L) ∧ ∀ c d, Occurs c d Q → Across c d L := by
  suffices ∀ {a b a' b' Q}, Occurs a b T → Trail n a' Q b' → Edge a a' n → Edge b b' n →
      Q.Pairwise (fun v w => ¬Rot v w) → (∀ v∈T, ∀ w∈Q, ¬Rot v w ∧ ¬Rot w v) →
      ∃ L e0, Trail n x L y ∧ (∀ w, w∈L ↔ w∈T ∨ w∈Q) ∧ L.Pairwise (fun v w => ¬Rot v w) ∧
      (∀ c d, Occurs c d T → (c,d)≠e0 → Occurs c d L) ∧ ∀ c d, Occurs c d Q → Occurs c d L by
    rcases ac with h|h
    · obtain ⟨L,e0,p1,p2,p3,p4,p5⟩ := this h q ea eb sQ cr
      exact ⟨L,e0,p1,p2,p3,p4,fun c d h => .inl (p5 c d h)⟩
    obtain ⟨L,e0,p1,p2,p3,p4,p5⟩ := this h (trail_reverse q) eb ea (by
      rw [List.pairwise_reverse]
      exact sQ.imp_of_mem fun _ hb h => not_rot_symm n0 (pQ _ hb) h) (fun v hv w hw => cr v hv w (by simpa using hw))
    exact ⟨L,e0,p1,fun w => by rw [p2,List.mem_reverse],p3,p4,
      fun c d h => .inr (p5 d c (occurs_reverse h))⟩
  intro a b a' b' Q o q ea eb sQ cr
  obtain ⟨A,B,rfl⟩ := o
  obtain ⟨t1,_,t2⟩ := trail_split t
  have eq : A++a::b::B=(A++[a])++(b::B) := by simp
  refine ⟨(A++[a])++(Q++(b::B)),(a,b),link t1 ea (link q (back eb) t2),?_,?_,?_,
    fun c d h => occurs_right (occurs_left h _) _⟩
  · intro w; simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ((h|h)|h|h|h) <;> simp [h]
    rintro ((h|h|h|h)|h) <;> simp [h]
  · rw [eq,List.pairwise_append] at sT
    refine List.pairwise_append.mpr ⟨sT.1,List.pairwise_append.mpr ⟨sQ,sT.2.1,?_⟩,?_⟩
    · intro v hv w hw; exact (cr w (by simp at hw ⊢; grind) v hv).2
    intro v hv w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact (cr v (by simp at hv ⊢; grind) w hw).1
    exact sT.2.2 v hv w hw
  intro c d h ne
  rw [eq] at h
  rcases occurs_append t1 t2 h with h|⟨rfl,rfl⟩|h
  · exact occurs_left h _
  · exact absurd rfl ne
  exact occurs_right (occurs_right h _) _

theorem two_rows (h : 2≤height m p X) (qm : q<m) (hq : On m p X q) :
    ∃ s, s<m ∧ On m p X s ∧ s≠q := by
  have ne : (activeRows m p X).erase q≠[] := by
    intro e
    have := List.length_erase_of_mem (mem_active.mpr ⟨qm,hq⟩)
    rw [e] at this; unfold height at h; simp at this; omega
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ ne
  have := mem_active.mp (List.mem_of_mem_erase hs)
  exact ⟨s,this.1,this.2,fun e => active_nodup.not_mem_erase (e ▸ hs)⟩

theorem rotate_row (mp : 0<m) (rm : r<m) (i) : ∃ s, s<m ∧ (s+i)%m=r := by
  refine ⟨(r+(m-i%m))%m,Nat.mod_lt _ mp,?_⟩
  have := Nat.mod_lt i mp
  have h := Nat.mod_add_div i m
  rw [Nat.mod_add_mod,show r+(m-i%m)+i=r+m*(i/m+1) by rw [Nat.mul_add,Nat.mul_one]; omega,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rm]
theorem jump_mod (r) : jump m p (r%m) x=jump m p r x := by
  funext i; simp only [jump,Nat.mod_mod]
theorem on_rot (k : Ctx m p) (px : Per x (m*p)) (r i) : On m p (R x i) r ↔ On m p x ((r+i)%m) := by
  unfold On
  rw [row_rot,Nat.add_comm i r,row_red x (r+i),rot_active k.pp (row_per px _)]
/-- carry a jump into any rotated copy -/
theorem jump_move (k : Ctx m p) (px : Per x (m*p)) (rm : r<m) (i) : ∃ s, s<m ∧ (s+i)%m=r ∧
    (On m p (R x i) s ↔ On m p x r) ∧ jump m p s (R x i)=R (jump m p r x) i := by
  obtain ⟨s,sm,e⟩ := rotate_row k.mp rm i
  exact ⟨s,sm,e,by rw [on_rot k px,e],by rw [jump_rot k.hp k.mp px,←jump_mod (s+i),e]⟩

def LowEar (m p : Nat) (C : List W) (nxt : W → W) (X u v : W) : Prop :=
  ∃ T Q e0, CellPath m p u v T ∧ Trail (m*p) u Q v ∧ (∀ w∈Q, Per w (m*p)) ∧
    Q.Pairwise (fun v w => ¬Rot v w) ∧ (∀ w, In Q w ↔ Desc m p C nxt X w) ∧
    ∀ a b, Occurs a b T → (a,b)≠e0 → Occurs a b Q

/-- a child cell of X, moved next to X: row r of the child is constant, the value ρ leads into X -/
theorem frame (k : Ctx m p) (ch : Chain m p C nxt) {h : Nat} (hX : height m p X=h+1) (h4 : h+1≤4)
    (pX : Per X (m*p)) (pD : Per D (m*p)) (hD : height m p D=h) (h1 : 1≤h)
    (nD : nxt (rep m p C D)=rep m p C X) :
    ∃ D' r ρ, Per D' (m*p) ∧ height m p D'=h ∧ rep m p C D'=rep m p C D ∧ r<m ∧ ¬On m p D' r ∧
      ∀ w, SameCell m p D' w → SameCell m p X (put m r ρ w) ∧ Edge (put m r ρ w) w (m*p) := by
  have X0 : 0<height m p X := by omega
  have D0 : 0<height m p D := by omega
  obtain ⟨DC,rD⟩ := rep_spec ch.sys pD D0
  obtain ⟨_,_,U,r0,rU,rm0,oU,cU⟩ := ch.up _ DC (by rw [rD.height k]; omega)
  rw [nD] at rU
  have UX : RC m p U X := (rU.symm k).trans k (rep_spec ch.sys pX X0).2
  obtain ⟨pU,i,cX⟩ := UX
  obtain ⟨r,rm,_,o1,e1⟩ := jump_move k pU rm0 i
  let U' := R U i
  let ρ := row m U' r
  have hU' : height m p U'=h+1 := by rw [cell_height k.hp k.po cX,hX]
  have aρ : Active p ρ := o1.mpr oU
  let D' := jump m p r U'
  have pU' : Per U' (m*p) := cX.1
  have pD' : Per D' (m*p) := jump_per k.hp k.mp pU' r
  have rcD : RC m p (rep m p C D) D' := by
    refine ⟨rD.1,i,?_⟩
    change SameCell m p _ (jump m p r (R U i))
    rw [e1]; exact cell_rot k.hp k.po k.mp cU i
  have hD' : height m p D'=h := by rw [←rcD.height k,rD.height k,hD]
  have eD : D'=put m r (hop p ρ) U' := jump_put k.mp rm
  have rowD : row m D' r=hop p ρ := by rw [eD,put_same k.mp rm]
  have offD : ¬On m p D' r := by
    have := put_height (p:=p) (w:=hop p ρ) (X:=U') k.mp rm
    rw [←eD,hD',hU',if_pos (show On m p U' r from aρ)] at this
    intro g
    rw [if_pos (by unfold On at g; rwa [rowD] at g)] at this
    omega
  have backD : put m r ρ D'=U' := by rw [eD,put_put]; exact put_self k.mp
  refine ⟨D',r,ρ,pD',hD',rep_unique k ch.sys DC rcD,rm,offD,?_⟩
  intro w hw
  have pρ : Per ρ p := aρ.1
  have fixed : row m w r=hop p ρ := by
    rcases hw.2.2 r rm with e|e
    · rw [e,rowD]
    rw [e,mate_const offD,rowD]
  constructor
  · have := put_cell (r:=r) k.mp pρ hw
    rw [backD] at this
    exact cell_trans k.hp k.po (cell_symm k.hp k.po cX) this
  apply back
  apply put_edge k.mp rm hw.2.1 pρ
  rw [fixed]; exact back (hop_edge k.hp aρ)

/-- the chain of X is the cell of X and the chain of its child -/
theorem desc_split (k : Ctx m p) (ch : Chain m p C nxt) {h : Nat} (hX : height m p X=h+1) (h4 : h+1≤4)
    (pX : Per X (m*p)) (pD : Per D (m*p)) (hD : height m p D=h) (h1 : 1≤h)
    (nD : nxt (rep m p C D)=rep m p C X) : Desc m p C nxt X w ↔ RC m p X w ∨ Desc m p C nxt D w := by
  have X0 : 0<height m p X := by omega
  obtain ⟨DC,rD⟩ := rep_spec ch.sys pD (by omega)
  constructor
  · rintro ⟨pw,hw,j,a,b⟩
    cases j with
    | zero => exact .inl (rep_rc k ch.sys pX pw X0 hw b.symm)
    | succ j =>
      right
      refine ⟨pw,hw,j,by omega,?_⟩
      obtain ⟨wC,rw'⟩ := rep_spec ch.sys pw hw
      obtain ⟨g1,g2⟩ := it_spec ch wC j (by rw [rw'.height k]; omega)
      rw [rw'.height k] at g2
      exact ch.inj _ g1 _ DC (by omega) (by rw [g2,rD.height k]; omega) (b.trans nD.symm)
  rintro (g|⟨pw,hw,j,a,b⟩)
  · exact ⟨g.right,by rw [←g.height k]; exact X0,0,by rw [g.height k]; rfl,(rep_eq k ch.sys g X0).symm⟩
  exact ⟨pw,hw,j+1,by omega,by rw [it,b,nD]⟩

/-- Insert a path for the chain of D into the cell of X, between the ends of any other edge of X. -/
theorem climb (k : Ctx m p) (ch : Chain m p C nxt) {h : Nat} (hX : height m p X=h+1) (h4 : h+1≤4)
    (pX : Per X (m*p)) (pD : Per D (m*p)) (hD : height m p D=h) (h1 : 1≤h)
    (nD : nxt (rep m p C D)=rep m p C X) {ρ : W} (off : ¬On m p D r)
    (lift : ∀ w, SameCell m p D w → SameCell m p X (put m r ρ w) ∧ Edge (put m r ρ w) w (m*p))
    (cz : SameCell m p D z) (qm : q<m) (oq : On m p D q)
    (t : Trail (m*p) z Q (turn m p q z)) (perD : ∀ w∈Q, Per w (m*p))
    (sepD : Q.Pairwise (fun v w => ¬Rot v w)) (covD : ∀ w, In Q w ↔ Desc m p C nxt D w)
    (cu : SameCell m p X u) (sm : s<m) (os : On m p X s)
    (ne1 : (put m r ρ z,turn m p q (put m r ρ z))≠(u,turn m p s u))
    (ne2 : (put m r ρ z,turn m p q (put m r ρ z))≠(turn m p s u,u)) :
    ∃ T L e0, CellPath m p u (turn m p s u) T ∧ Trail (m*p) u L (turn m p s u) ∧
      (∀ w∈L, Per w (m*p)) ∧ L.Pairwise (fun v w => ¬Rot v w) ∧
      (∀ w, In L w ↔ Desc m p C nxt X w) ∧ (∀ a b, Occurs a b T → (a,b)≠e0 → Occurs a b L) ∧
      ∀ a b, Occurs a b Q → Across a b L := by
  have qr : q≠r := fun e => off (e ▸ oq)
  have cz2 : SameCell m p D (turn m p q z) :=
    cell_trans k.hp k.po cz (turn_cell k.hp k.po k.mp qm cz.2.1)
  have Z2 : put m r ρ (turn m p q z)=turn m p q (put m r ρ z) := put_turn k.mp qm qr
  have oZ : On m p (put m r ρ z) q := by
    unfold On; rw [put_other k.mp qm qr]; exact (cell_on k.hp k.po cz qm).mp oq
  have hu : 0<height m p u := by rw [←cell_height k.hp k.po cu]; omega
  obtain ⟨T,tp,ac⟩ := cell_path_through k (x:=u) (w:=put m r ρ z) (r:=q) (s:=s)
    (by rw [←cell_height k.hp k.po cu]; omega)
    (cell_trans k.hp k.po (cell_symm k.hp k.po cu) (lift z cz).1) qm sm
    ((cell_on k.hp k.po cu qm).mp ((cell_on k.hp k.po (lift z cz).1 qm).mpr oZ))
    ((cell_on k.hp k.po cu sm).mp os) ne1 ne2
  have hT : ∀ w∈T, height m p w=h+1 := fun w hw => by
    rw [←cell_height k.hp k.po ((tp.2.2 w).mp hw),←cell_height k.hp k.po cu,hX]
  have hQ : ∀ w∈Q, height m p w≤h := fun w hw => by
    obtain ⟨_,_,j,e,_⟩ := (covD w).mp ⟨w,hw,0,DD.r0 _⟩
    omega
  have rot_h : ∀ {v w}, Per v (m*p) → Rot v w → height m p v=height m p w := by
    rintro v w pv ⟨i,rfl⟩; exact (height_rot k.hp k.mp pv i).symm
  obtain ⟨L,e0,t1,mem,sep,occ,occ2⟩ := splice tp.1 ac t (lift z cz).2 (by
      have := (lift _ cz2).2; rwa [Z2] at this) (cell_sep k hu tp) sepD k.n0 perD (by
    intro v hv w hw
    have a := hT v hv
    have b := hQ w hw
    exact ⟨fun g => by have := rot_h (cell_per tp v hv) g; omega,
      fun g => by have := rot_h (perD w hw) g; omega⟩)
  refine ⟨T,L,e0,tp,t1,?_,sep,?_,occ,occ2⟩
  · intro w hw
    rcases (mem w).mp hw with g|g
    · exact cell_per tp w g
    exact perD w g
  intro w
  have : In L w ↔ In T w ∨ In Q w := by
    rw [←in_append]; simp only [In,mem,List.mem_append]
  rw [this,cell_in k cu.2.1 tp,covD,desc_split k ch hX h4 pX pD hD h1 nD]
  exact or_congr ⟨fun g => (RC.of cu).trans k g,fun g => ((RC.of cu).symm k).trans k g⟩ Iff.rfl

/-- Three edges of one square: two of them cannot be forbidden by the same edge. -/
theorem three {β γ : W → W → Prop} {a b c d a' b' : W} {f : W → W}
    (rb : ∀ a b c d, β a b → β c d → (f a=f c ∧ f b=f d) ∨ (f a=f d ∧ f b=f c))
    (rc : ∀ a b c d, γ a b → γ c d → (f a=f c ∧ f b=f d) ∨ (f a=f d ∧ f b=f c))
    (h1 : f a=f b) (h2 : f c=f a) (h3 : f d≠f a) (h4 : f a'=f d) (h5 : f b'=f d)
    (x : β a b ∨ γ a b) (y : β c d ∨ γ c d) (z : β a' b' ∨ γ a' b') : False := by
  have p1 := rb a b c d; have p2 := rb a b a' b'; have p3 := rb c d a' b'
  have q1 := rc a b c d; have q2 := rc a b a' b'; have q3 := rc c d a' b'
  grind

theorem low (k : Ctx m p) (ch : Chain m p C nxt) : ∀ h X, height m p X=h → 1≤h → h≤4 →
    Per X (m*p) → ∀ a0 b0, ∃ β : W → W → Prop,
      (∀ a b c d, β a b → β c d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) ∧ (h=1 → ∀ a b, ¬β a b) ∧
      (3≤h → ¬β a0 b0) ∧
      ∀ u s, SameCell m p X u → s<m → On m p X s → ¬β u (turn m p s u) →
        LowEar m p C nxt X u (turn m p s u) := by
  intro h
  induction h with
  | zero => intro X _ h; omega
  | succ h ih =>
    intro X hX _ h4 pX a0 b0
    have X0 : 0<height m p X := by omega
    by_cases child : ∃ D, Per D (m*p) ∧ height m p D=h ∧ 1≤h ∧ nxt (rep m p C D)=rep m p C X
    · obtain ⟨D0,pD0,hD0,h1,nD0⟩ := child
      obtain ⟨D,r,ρ,pD,hD,repD,rm,off,lift⟩ := frame k ch hX h4 pX pD0 hD0 h1 nD0
      have nD : nxt (rep m p C D)=rep m p C X := by rw [repD,nD0]
      obtain ⟨β,rare,none,_,ear⟩ := ih D hD h1 (by omega) pD a0 b0
      let γ : W → W → Prop := fun a b =>
        (put m r ρ a,put m r ρ b)=(a0,b0) ∨ (put m r ρ a,put m r ρ b)=(b0,a0)
      -- an edge of the child cell that may be used
      have pick : ∃ z q, SameCell m p D z ∧ q<m ∧ On m p D q ∧ ¬β z (turn m p q z) ∧
          (2≤h → ¬γ z (turn m p q z)) := by
        obtain ⟨q,qm,oq⟩ := height_pos.mp (show 0<height m p D by omega)
        by_cases h2 : h=1
        · exact ⟨D,q,cell_refl pD,qm,oq,none h2 _ _,by omega⟩
        obtain ⟨s,sm,os,sq⟩ := two_rows (show 2≤height m p D by omega) qm oq
        have sr : s≠r := fun e => off (e ▸ os)
        have cs := turn_cell k.hp k.po k.mp sm pD
        apply Classical.byContradiction; intro no
        have bad : ∀ z q, SameCell m p D z → q<m → On m p D q → β z (turn m p q z) ∨ γ z (turn m p q z) := by
          intro z q a b c
          apply Classical.byContradiction; intro n
          exact no ⟨z,q,a,b,c,fun g => n (.inl g),fun _ g => n (.inr g)⟩
        have fp (w) : row m (put m r ρ w) s=row m w s := put_other k.mp sm sr
        have ne := mate_ne k.hp k.po os
        have r1 : row m (turn m p s D) s=mate p (row m D s) := by rw [turn_row k.mp sm sm,if_pos rfl]
        have r2 (w) : row m (turn m p q w) s=row m w s := by rw [turn_row k.mp qm sm,if_neg sq]
        refine three (f:=fun w => row m w s) (β:=β) (γ:=γ) ?_ ?_ (r2 D).symm rfl
          (by dsimp only; rw [r1]; exact ne) rfl (r2 _)
          (bad D q (cell_refl pD) qm oq) (bad D s (cell_refl pD) sm os) (bad _ q cs qm oq)
        · intro a b c d x y
          rcases rare _ _ _ _ x y with ⟨e,f⟩|⟨e,f⟩
          · exact .inl ⟨by rw [e],by rw [f]⟩
          exact .inr ⟨by rw [e],by rw [f]⟩
        intro a b c d x y
        dsimp only
        rw [←fp a,←fp b,←fp c,←fp d]
        rcases x with x|x <;> rcases y with y|y <;> obtain ⟨x1,x2⟩ := Prod.mk.inj x <;>
          obtain ⟨y1,y2⟩ := Prod.mk.inj y <;> rw [x1,x2,y1,y2] <;> simp
      obtain ⟨z,q,cz,qm,oq,good,avoid⟩ := pick
      have qr : q≠r := fun e => off (e ▸ oq)
      let Z := put m r ρ z
      refine ⟨fun a b => (Z,turn m p q Z)=(a,b) ∨ (Z,turn m p q Z)=(b,a),?_,by omega,?_,?_⟩
      · rintro a b c d (e|e) (f|f) <;> rw [e] at f <;> injection f with f g
        · exact .inl ⟨f,g⟩
        · exact .inr ⟨f,g⟩
        · exact .inr ⟨g,f⟩
        exact .inl ⟨g,f⟩
      · intro h3 g
        apply avoid (by omega)
        simp only [γ]; rw [put_turn k.mp qm qr]; exact g
      intro u s cu sm os nb
      obtain ⟨_,QD,_,_,tD,perD,sepD,covD,_⟩ := ear z q cz qm oq good
      obtain ⟨T,L,e0,a1,a2,a3,a4,a5,a6,_⟩ := climb k ch hX h4 pX pD hD h1 nD off lift cz qm oq tD
        perD sepD covD cu sm os (fun e => nb (.inl e)) (fun e => nb (.inr e))
      exact ⟨T,L,e0,a1,a2,a3,a4,a5,a6⟩
    refine ⟨fun _ _ => False,by simp,by simp,by simp,?_⟩
    intro u s cu sm os _
    obtain ⟨T,tp⟩ := cell_path k.hp k.po k.mp (turn_cell k.hp k.po k.mp sm cu.2.1)
      (flip_parity (turn_edge k.hp k.po k.mp sm cu.2.1 ((cell_on k.hp k.po cu sm).mp os)))
    refine ⟨T,T,(X,X),tp,tp.1,cell_per tp,cell_sep k (by rw [←cell_height k.hp k.po cu]; exact X0) tp,?_,
      fun _ _ h _ => h⟩
    intro w
    rw [cell_in k cu.2.1 tp]
    refine ⟨fun g => ?_,?_⟩
    · have g := (RC.of cu).trans k g
      exact ⟨g.right,by rw [←g.height k]; exact X0,0,by rw [g.height k]; rfl,(rep_eq k ch.sys g X0).symm⟩
    rintro ⟨pw,hw,j,a,b⟩
    cases j with
    | zero => exact (RC.of cu).symm k |>.trans k (rep_rc k ch.sys pX pw X0 hw b.symm)
    | succ j =>
      obtain ⟨wC,rw'⟩ := rep_spec ch.sys pw hw
      obtain ⟨g1,g2⟩ := it_spec ch wC j (by rw [rw'.height k]; omega)
      rw [rw'.height k] at g2
      exact False.elim (child ⟨_,(ch.sys.1 _ g1).1,by omega,by omega,by rw [rep_mem k ch.sys g1]; exact b⟩)
end Assemble
#print axioms Assemble.low
