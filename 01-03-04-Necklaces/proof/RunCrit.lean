import ZoneFacts
/-! A linear criterion for `Safe` on run lists.

`runS n ((1,z)::L) e` is the canonical stream `1 0^z 1^{o₁} 0^{z₁} … 1^e`. Everything below reduces
canonicity (`Big`, ties included) and the corrected zone tests of `ZoneFacts` to linear arithmetic on the
entries. All predicates are structural recursions, so on an explicit list `simp only` turns them into
formulas for `omega`. Fuel only bounds the depth of a comparison; too little fuel makes a premise harder
to prove, never unsound. -/
namespace Opus01
open DD DD.Blocks

/-- the alternating run lengths of a list of pairs, followed by `T` -/
def flatT : Runs → List Nat → List Nat
  | [],T => T
  | (o,z)::L,T => o::z::flatT L T

/-- `w` reads runs of the lengths `X` from position `p`, the first run having letter `b` -/
def Fol (w : W) : Nat → Bool → List Nat → Prop
  | _,_,[] => True
  | p,b,x::X => 0<x ∧ (∀ j, j<x → w (p+j)=b) ∧ Fol w (p+x) (!b) X

/-- the first list beats the second in the order of `LtG`; `c` is the number of ones read before -/
def Win : Nat → Nat → Bool → List Nat → List Nat → Prop
  | f+1,c,false,x::X,y::Y => (x=y ∧ Win f c true X Y) ∨ (x<y ∧ X≠[] ∧ c%2=0) ∨ (y<x ∧ Y≠[] ∧ c%2=1)
  | f+1,c,true,x::X,y::Y => (x=y ∧ Win f (c+x) false X Y) ∨ (x<y ∧ X≠[] ∧ (c+x)%2=1) ∨
      (y<x ∧ Y≠[] ∧ (c+y)%2=0)
  | _,_,_,_,_ => False

/-- necessary for agreement up to offset `D`, from offset `a` -/
def Agr (D : Nat) : Nat → Nat → List Nat → List Nat → Prop
  | f+1,a,x::X,y::Y => (x=y ∧ (D≤a+x ∨ Agr D f (a+x) X Y)) ∨ (D≤a+x ∧ D≤a+y) ∨ (x<y ∧ X=[]) ∨ (y<x ∧ Y=[])
  | _,_,_,_ => True

/-- `K p c z X` for every zero run: `p` is the index of its first zero, `c` the number of ones before it,
`z` its length, `X` the runs after it -/
def Every (T : List Nat) (K : Nat → Nat → Nat → List Nat → Prop) : Nat → Nat → Runs → Prop
  | _,_,[] => True
  | a,c,(o,z)::L => K (a+o) (c+o) z (flatT L T) ∧ Every T K (a+o+z) (c+o) L

def Pairs (T : List Nat) (K : Nat → Nat → Nat → List Nat → Nat → Nat → Nat → List Nat → Prop) :
    Nat → Nat → Runs → Prop
  | _,_,[] => True
  | a,c,(o,z)::L => Every T (K (a+o) (c+o) z (flatT L T)) (a+o+z) (c+o) L ∧ Pairs T K (a+o+z) (c+o) L

/-- some zero run begins at index `t` -/
def Here (t : Nat) : Nat → Runs → Prop
  | _,[] => False
  | a,(o,z)::L => a+o=t ∨ Here t (a+o+z) L

def Pos (L : Runs) : Prop := ∀ p ∈ L, 0<p.1 ∧ 0<p.2

theorem pos_nil : Pos [] := by intro p h;simp at h
theorem pos_cons {o z : Nat} {L : Runs} : Pos ((o,z)::L) ↔ 0<o ∧ 0<z ∧ Pos L := by
  simp [Pos,and_assoc]

theorem fol_flat {w : W} {T : List Nat} : ∀ (L : Runs) (p : Nat), Pos L →
    (∀ pre o z post, L=pre++(o,z)::post → ∀ j, j<o+z → w (p+RunWords.size pre+j)=decide (j<o)) →
    Fol w (p+RunWords.size L) true T → Fol w p true (flatT L T) := by
  intro L
  induction L with
  | nil => intro p _ _ t;simpa [RunWords.size,flatT] using t
  | cons q L ih =>
    obtain ⟨o,z⟩ := q
    intro p v f t
    have hq := v (o,z) (by simp)
    have s : RunWords.size ((o,z)::L)=o+z+RunWords.size L := by simp [RunWords.size]
    refine ⟨hq.1,?_,hq.2,?_,?_⟩
    · intro j l
      have := f [] o z L rfl j (by omega)
      simpa [RunWords.size,l] using this
    · intro j l
      have := f [] o z L rfl (o+j) (by omega)
      rw [show p+o+j=p+RunWords.size []+(o+j) by simp [RunWords.size];omega,this]
      simp
    have := ih (p+o+z) (fun q hq => v q (List.mem_cons_of_mem _ hq)) (by
      intro pre o' z' post e j l
      have := f ((o,z)::pre) o' z' post (by rw [e];rfl) j l
      rw [← this];congr 1
      simp [RunWords.size];omega) (by rw [s] at t;rwa [show p+o+z+RunWords.size L=p+(o+z+RunWords.size L) by omega])
    simpa using this

theorem fol_win {w : W} : ∀ (f c : Nat) (b : Bool) (X Y : List Nat) (p q : Nat), Fol w p b X → Fol w q b Y →
    Win f c b X Y → ∃ k, (∀ j, j<k → w (p+j)=w (q+j)) ∧ w (p+k)≠w (q+k) ∧
      (decide (c%2=1) ^^ P (R w p) (k+1))=true := by
  have run : ∀ (p x : Nat) (b : Bool), (∀ j, j<x → w (p+j)=b) → P (R w p) x=(b && decide (x%2=1)) := by
    intro p x b
    induction x with
    | zero => intro _;simp [P]
    | succ x ih =>
      intro h
      rw [P,ih (fun j l => h j (by omega)),R,h x (by omega)]
      rcases Nat.mod_two_eq_zero_or_one x with e|e <;> cases b <;> simp [Nat.add_mod,e]
  have head : ∀ (p : Nat) (b : Bool) (X : List Nat), Fol w p b X → X≠[] → w p=b := by
    intro p b X h ne
    cases X with
    | nil => exact absurd rfl ne
    | cons x X => simpa using h.2.1 0 h.1
  intro f
  induction f with
  | zero => intro c b X Y p q _ _ h;simp [Win] at h
  | succ f ih =>
    intro c b X Y p q hX hY h
    cases X with
    | nil => cases b <;> simp [Win] at h
    | cons x X =>
    cases Y with
    | nil => cases b <;> simp [Win] at h
    | cons y Y =>
    obtain ⟨x0,ax,fx⟩ := hX
    obtain ⟨y0,ay,fy⟩ := hY
    have key : (x=y ∧ Win f (c+(if b then x else 0)) (!b) X Y) ∨
        (x<y ∧ X≠[] ∧ (c+(if b then x else 1))%2=1) ∨ (y<x ∧ Y≠[] ∧ (c+(if b then y+1 else 0))%2=1) := by
      cases b with
      | false =>
        rcases h with ⟨e,h⟩|⟨l,n,h⟩|⟨l,n,h⟩
        · exact Or.inl ⟨e,h⟩
        · exact Or.inr (Or.inl ⟨l,n,by simp;omega⟩)
        · exact Or.inr (Or.inr ⟨l,n,by simpa using h⟩)
      | true =>
        rcases h with ⟨e,h⟩|⟨l,n,h⟩|⟨l,n,h⟩
        · exact Or.inl ⟨e,h⟩
        · exact Or.inr (Or.inl ⟨l,n,by simpa using h⟩)
        · exact Or.inr (Or.inr ⟨l,n,by simp;omega⟩)
    clear h
    rcases key with ⟨e,h⟩|⟨l,n,h⟩|⟨l,n,h⟩
    · subst e
      obtain ⟨k,s,d,g⟩ := ih _ _ X Y (p+x) (q+x) fx fy h
      refine ⟨x+k,?_,by simpa [Nat.add_assoc] using d,?_⟩
      · intro j l
        by_cases t : j<x
        · rw [ax j t,ay j t]
        have := s (j-x) (by omega)
        rwa [show p+x+(j-x)=p+j by omega,show q+x+(j-x)=q+j by omega] at this
      rw [show x+k+1=x+(k+1) by omega,pa,run p x b ax,rr]
      revert g
      cases b <;> rcases Nat.mod_two_eq_zero_or_one c with e|e <;>
        rcases Nat.mod_two_eq_zero_or_one x with e'|e' <;> simp [Nat.add_mod,e,e']
    · have hd := head _ _ _ fx n
      refine ⟨x,fun j t => by rw [ax j t,ay j (by omega)],by rw [hd,ay x l];cases b <;> decide,?_⟩
      rw [P,run p x b ax,R,hd]
      revert h
      cases b <;> rcases Nat.mod_two_eq_zero_or_one c with e|e <;>
        rcases Nat.mod_two_eq_zero_or_one x with e'|e' <;> simp [Nat.add_mod,e,e']
    · have hd := head _ _ _ fy n
      refine ⟨y,fun j t => by rw [ax j (by omega),ay j t],by rw [hd,ax y l];cases b <;> decide,?_⟩
      rw [P,run p y b (fun j t => ax j (by omega)),R,ax y l]
      revert h
      cases b <;> rcases Nat.mod_two_eq_zero_or_one c with e|e <;>
        rcases Nat.mod_two_eq_zero_or_one y with e'|e' <;> simp [Nat.add_mod,e,e']

theorem Fol.first {w : W} {p : Nat} {b : Bool} {X : List Nat} (h : Fol w p b X) (ne : X≠[]) : w p=b := by
  cases X with
  | nil => exact absurd rfl ne
  | cons x X => simpa using h.2.1 0 h.1

theorem fol_agr {w : W} {D : Nat} : ∀ (f a : Nat) (b : Bool) (X Y : List Nat) (p q : Nat),
    Fol w (p+a) b X → Fol w (q+a) b Y → (∀ j, j<D → w (p+j)=w (q+j)) → Agr D f a X Y := by
  intro f
  induction f with
  | zero => intros;simp [Agr]
  | succ f ih =>
    intro a b X Y p q hX hY h
    cases X with
    | nil => simp [Agr]
    | cons x X =>
    cases Y with
    | nil => simp [Agr]
    | cons y Y =>
    obtain ⟨x0,ax,fx⟩ := hX
    obtain ⟨y0,ay,fy⟩ := hY
    rw [Agr]
    rcases Nat.lt_trichotomy x y with l|l|l
    · by_cases n : X=[]
      · exact Or.inr (Or.inr (Or.inl ⟨l,n⟩))
      refine Or.inr (Or.inl ?_)
      have : D≤a+x := by
        apply Nat.le_of_not_lt;intro t
        have g := h (a+x) t
        rw [←Nat.add_assoc,←Nat.add_assoc,fx.first n,ay x l] at g
        cases b <;> contradiction
      omega
    · subst l
      by_cases t : D≤a+x
      · exact Or.inl ⟨rfl,Or.inl t⟩
      exact Or.inl ⟨rfl,Or.inr (ih _ _ X Y p q (by rwa [←Nat.add_assoc]) (by rwa [←Nat.add_assoc]) h)⟩
    by_cases n : Y=[]
    · exact Or.inr (Or.inr (Or.inr ⟨l,n⟩))
    refine Or.inr (Or.inl ?_)
    have : D≤a+y := by
      apply Nat.le_of_not_lt;intro t
      have g := h (a+y) t
      rw [←Nat.add_assoc,←Nat.add_assoc,fy.first n,ax y l] at g
      cases b <;> contradiction
    omega

theorem size_cons {o z : Nat} {L : Runs} : RunWords.size ((o,z)::L)=o+z+RunWords.size L := by
  simp [RunWords.size]
theorem ones_cons {o z : Nat} {L : Runs} : RunWords.ones ((o,z)::L)=o+RunWords.ones L := by
  simp [RunWords.ones]

theorem runPar {w : W} {p x c : Nat} {b : Bool} (e : P w p=decide (c%2=1)) (h : ∀ j, j<x → w (p+j)=b) :
    P w (p+x)=decide ((c+(if b then x else 0))%2=1) := by
  induction x with
  | zero => simpa using e
  | succ x ih =>
    rw [←Nat.add_assoc,P,ih (fun j l => h j (by omega)),h x (by omega)]
    cases b with
    | false => simp
    | true =>
      simp only [if_true]
      rcases Nat.mod_two_eq_zero_or_one (c+x) with q|q
      · rw [q,show (c+(x+1))%2=1 by omega];rfl
      rw [q,show (c+(x+1))%2=0 by omega];rfl

/-- the state at the zero run chosen by a split -/
theorem fol_split {w : W} {T : List Nat} {o z : Nat} {post : Runs} : ∀ (pre : Runs) (a c : Nat),
    Fol w a true (flatT (pre++(o,z)::post) T) → P w a=decide (c%2=1) →
    Fol w (a+RunWords.size pre+o) false (z::flatT post T) ∧
      P w (a+RunWords.size pre+o)=decide ((c+RunWords.ones pre+o)%2=1) := by
  intro pre
  induction pre with
  | nil =>
    intro a c h e
    obtain ⟨_,g,f⟩ := h
    have := runPar e g
    simpa [RunWords.size,RunWords.ones] using ⟨f,this⟩
  | cons q pre ih =>
    obtain ⟨u,v⟩ := q
    intro a c h e
    obtain ⟨_,g,_,g',f⟩ := h
    have := ih (a+u+v) (c+u) f (by simpa using runPar (runPar e g) g')
    rw [size_cons,ones_cons]
    rwa [show a+(u+v+RunWords.size pre)+o=a+u+v+RunWords.size pre+o by omega,
      show c+(u+RunWords.ones pre)+o=c+u+RunWords.ones pre+o by omega]

theorem Every.get {T K} {o z : Nat} {post : Runs} : ∀ (pre : Runs) (a c : Nat),
    Every T K a c (pre++(o,z)::post) →
    K (a+RunWords.size pre+o) (c+RunWords.ones pre+o) z (flatT post T) := by
  intro pre
  induction pre with
  | nil => intro a c h;simpa [RunWords.size,RunWords.ones] using h.1
  | cons q pre ih =>
    obtain ⟨u,v⟩ := q
    intro a c h
    have := ih _ _ h.2
    rw [size_cons,ones_cons]
    rwa [show a+(u+v+RunWords.size pre)+o=a+u+v+RunWords.size pre+o by omega,
      show c+(u+RunWords.ones pre)+o=c+u+RunWords.ones pre+o by omega]

theorem Pairs.get {T K} {o z : Nat} {post : Runs} : ∀ (pre : Runs) (a c : Nat),
    Pairs T K a c (pre++(o,z)::post) →
    Every T (K (a+RunWords.size pre+o) (c+RunWords.ones pre+o) z (flatT post T))
      (a+RunWords.size pre+o+z) (c+RunWords.ones pre+o) post := by
  intro pre
  induction pre with
  | nil => intro a c h;simpa [RunWords.size,RunWords.ones] using h.1
  | cons q pre ih =>
    obtain ⟨u,v⟩ := q
    intro a c h
    have := ih _ _ h.2
    rw [size_cons,ones_cons]
    rwa [show a+(u+v+RunWords.size pre)+o=a+u+v+RunWords.size pre+o by omega,
      show c+(u+RunWords.ones pre)+o=c+u+RunWords.ones pre+o by omega]

theorem here_split {o z : Nat} {post : Runs} : ∀ (pre : Runs) (a : Nat),
    Here (a+RunWords.size pre+o) a (pre++(o,z)::post) := by
  intro pre
  induction pre with
  | nil => intro a;exact Or.inl (by simp [RunWords.size])
  | cons q pre ih =>
    obtain ⟨u,v⟩ := q
    intro a
    have := ih (a+u+v)
    rw [size_cons]
    rw [show a+u+v+RunWords.size pre+o=a+(u+v+RunWords.size pre)+o by omega] at this
    exact Or.inr this

theorem split_pair {o z o' z' : Nat} {B' : Runs} : ∀ (A : Runs) (B A' : Runs),
    A++(o,z)::B=A'++(o',z')::B' → RunWords.size A+o<RunWords.size A'+o' →
    ∃ M, B=M++(o',z')::B' ∧ A'=A++(o,z)::M := by
  intro A
  induction A with
  | nil =>
    intro B A' e l
    cases A' with
    | nil => simp at e;simp [RunWords.size] at l;omega
    | cons q A' =>
      simp at e
      exact ⟨A',e.2,by rw [e.1];rfl⟩
  | cons p A ih =>
    obtain ⟨u,v⟩ := p
    intro B A' e l
    cases A' with
    | nil =>
      simp at e
      rw [size_cons,e.1.1] at l
      simp [RunWords.size] at l;omega
    | cons q A' =>
      simp at e
      obtain ⟨rfl,e⟩ := e
      rw [size_cons,size_cons] at l
      obtain ⟨M,a,b⟩ := ih B A' e (by omega)
      exact ⟨M,a,by rw [b];rfl⟩

theorem Fol.shift {w : W} (pw : Per w n) : ∀ (X : List Nat) (p : Nat) (b : Bool), Fol w p b X → Fol w (n+p) b X := by
  intro X
  induction X with
  | nil => intros;trivial
  | cons x X ih =>
    rintro p b ⟨a,f,g⟩
    refine ⟨a,fun j l => ?_,?_⟩
    · rw [Nat.add_assoc,pw.atAdd];exact f j l
    rw [Nat.add_assoc];exact ih _ _ g

/-- what follows the last zero run: the final ones with the leading 1, then the word again -/
abbrev wrap (z : Nat) (L : Runs) (e : Nat) : List Nat := (e+1)::z::flatT L [e+1]

theorem RunForm.fol {z e : Nat} {L : Runs} (r : RunForm n ((1,z)::L) e) :
    Fol (runS n ((1,z)::L) e) 0 true (flatT ((1,z)::L) (wrap z L e)) := by
  have len := r.len
  have f : ∀ pre o z' post, (1,z)::L=pre++(o,z')::post → ∀ j, j<o+z' →
      runS n ((1,z)::L) e (0+RunWords.size pre+j)=decide (j<o) := by
    intro pre o z' post q j l
    have r' := r
    rw [q] at r' ⊢
    rw [Nat.zero_add];exact r'.letter l
  have last : ∀ j, j<e+1 → runS n ((1,z)::L) e (0+RunWords.size ((1,z)::L)+j)=true :=
    fun j l => r.last (by omega) (by omega)
  have once : Fol (runS n ((1,z)::L) e) 0 true (flatT ((1,z)::L) [e+1]) :=
    fol_flat _ _ r.pos f ⟨by omega,last,trivial⟩
  apply fol_flat _ _ r.pos f
  refine ⟨by omega,last,?_⟩
  have := Fol.shift RunForm.per _ _ _ once.2.2
  rwa [show 0+RunWords.size ((1,z)::L)+(e+1)=n+(0+1) by omega]

theorem RunForm.one {L : Runs} {i z e : Nat} (r : RunForm n L e) (a : At L i z) : runS n L e i=true := by
  obtain ⟨pre,o,post,rfl,g⟩ := a
  have p := r.pos (o,z) (by simp)
  rw [show i=RunWords.size pre+(o-1) by omega,r.letter (by omega)]
  exact decide_eq_true (by omega)

/-- a zero run at a positive index, with the run data seen from it -/
theorem RunForm.away {z e : Nat} {L : Runs} (r : RunForm n ((1,z)::L) e) {i u : Nat} (i0 : 0<i)
    (a : At ((1,z)::L) i u) : ∃ pre o post, L=pre++(o,u)::post ∧
      i+1=1+z+RunWords.size pre+o ∧
      Fol (runS n ((1,z)::L) e) (i+1) false (u::flatT post (wrap z L e)) ∧
      P (runS n ((1,z)::L) e) (i+1)=decide ((1+RunWords.ones pre+o)%2=1) := by
  have F := r.fol
  obtain ⟨pre,o,post,q,s⟩ := a
  cases pre with
  | nil => simp at q;simp [RunWords.size] at s;omega
  | cons p pre =>
    simp at q
    obtain ⟨rfl,q⟩ := q
    rw [size_cons] at s
    have := fol_split (o:=o) (z:=u) (post:=post) ((1,z)::pre) 0 0 (by rw [List.cons_append,←q];exact F) rfl
    rw [size_cons,ones_cons] at this
    refine ⟨pre,o,post,q,s,?_,?_⟩
    · have := this.1
      rwa [show 0+(1+z+RunWords.size pre)+o=i+1 by omega] at this
    have := this.2
    rwa [show 0+(1+z+RunWords.size pre)+o=i+1 by omega,
      show 0+(1+RunWords.ones pre)+o=1+RunWords.ones pre+o by omega] at this

/-- Canonicity of a run list, ties included, for any number of zero runs. -/
theorem big_crit {z e : Nat} {L : Runs} (f : Nat) (len : n=RunWords.size ((1,z)::L)+e)
    (pos : Opus01.Pos ((1,z)::L))
    (canon : Every (wrap z L e)
      (fun _ _ z' X => Win f 1 false (z::flatT L (wrap z L e)) (z'::X)) (1+z) 1 L) :
    Big (runS n ((1,z)::L) e) := by
  have r : RunForm n ((1,z)::L) e := ⟨len,pos,by simp⟩
  have F := r.fol
  have F1 : Fol (runS n ((1,z)::L) e) (0+1) false (z::flatT L (wrap z L e)) := F.2.2
  have n0 := r.zero
  have w0 := r.head
  apply bigOf RunForm.per n0 ⟨w0,F1.first (by simp)⟩
  intro i i0 il t
  obtain ⟨u,a⟩ := r.ten il t
  obtain ⟨pre,o,post,q,s,f2,_⟩ := r.away i0 a
  have k : Win f 1 false (z::flatT L (wrap z L e)) (u::flatT post (wrap z L e)) := by
    have c := canon
    generalize wrap z L e=T at c ⊢
    generalize z::flatT L T=X0 at c ⊢
    rw [q] at c;exact Every.get pre _ _ c
  obtain ⟨k,eq,ne,par⟩ := fol_win _ _ _ _ _ _ _ F1 f2 k
  refine ⟨1+k,?_,by simpa [R,Nat.add_assoc] using ne,?_⟩
  · intro j l
    by_cases j0 : j=0
    · subst j0;rw [R,Nat.add_zero,w0,t.1]
    have := eq (j-1) (by omega)
    rwa [show 0+1+(j-1)=j by omega,show i+1+(j-1)=i+j by omega] at this
  rw [Nat.add_assoc,pa]
  simpa [P,w0] using par

/-- a well-formed canonical run list whose word avoids every repair zone -/
structure SafeRun (n : Nat) (L : Runs) (e : Nat) : Prop where
  form : RunForm n L e
  safe : Safe n (runS n L e)

/-- **Linear criterion.** `Big` and zone avoidance for a run list with at most six zero runs, n≥17. -/
theorem safe_crit {z e : Nat} {L : Runs} (f g : Nat) (n17 : 17≤n) (len : n=RunWords.size ((1,z)::L)+e)
    (pos : Opus01.Pos ((1,z)::L)) (short : L.length≤5)
    (canon : Every (wrap z L e)
      (fun _ _ z' X => Win f 1 false (z::flatT L (wrap z L e)) (z'::X)) (1+z) 1 L)
    (small : ∀ d, 5≤d → d%2=1 → n=3*d → Pairs (wrap z L e) (fun p c y X p' _ y' X' => p=d+1 → p'=2*d+1 →
      ¬(Agr (d-1) g 1 (y::X) (y'::X') ∧ (Agr (d-1) g 1 (z::flatT L (wrap z L e)) (y::X) ∨ c%2=1)) ∧
      ¬(z+1=d ∧ y+3=d ∧ d≤y'+2)) (1+z) 1 L)
    (large : ∀ d, 5≤d → d%2=1 → 5*d≤n → Here (3*d+1) (1+z) L →
      Pairs (wrap z L e) (fun p _ y _ p' _ y' _ => p=d+1 → p'=2*d+1 →
      ¬(y=y' ∨ (d≤y+2 ∧ d≤y'+2)) ∧ ¬(z+1=d ∧ y+3=d ∧ d≤y'+2)) (1+z) 1 L)
    (three : z=2 → n%3=0 → Here 7 (1+z) L → Here 10 (1+z) L →
      Every (wrap z L e) (fun p _ y _ => p=5 → y=1 → False) (1+z) 1 L) :
    SafeRun n ((1,z)::L) e := by
  have r : RunForm n ((1,z)::L) e := ⟨len,pos,by simp⟩
  have F := r.fol
  have F1 : Fol (runS n ((1,z)::L) e) (0+1) false (z::flatT L (wrap z L e)) := F.2.2
  have n0 := r.zero
  have w0 := r.head
  have away : ∀ {i u : Nat}, 0<i → At ((1,z)::L) i u → _ := fun i0 a => r.away i0 a
  have here : ∀ {i u : Nat}, 0<i → At ((1,z)::L) i u → Here (i+1) (1+z) L := by
    intro i u i0 a
    obtain ⟨pre,o,post,q,s,_,_⟩ := away i0 a
    rw [q,s];exact here_split _ _
  have pair : ∀ {i i' u u' : Nat} {K}, 0<i → i<i' → At ((1,z)::L) i u → At ((1,z)::L) i' u' →
      Pairs (wrap z L e) K (1+z) 1 L → ∃ c X c' X', K (i+1) c u X (i'+1) c' u' X' ∧
        Fol (runS n ((1,z)::L) e) (i+1) false (u::X) ∧ Fol (runS n ((1,z)::L) e) (i'+1) false (u'::X') ∧
        P (runS n ((1,z)::L) e) (i+1)=decide (c%2=1) := by
    intro i i' u u' K i0 l a b k
    obtain ⟨A,o,B,q,s,f1,p1⟩ := away i0 a
    obtain ⟨A',o',B',q',s',f2,_⟩ := away (by omega) b
    obtain ⟨M,e1,e2⟩ := split_pair A B A' (q.symm.trans q') (by omega)
    revert k
    generalize wrap z L e=T at f1 f2 ⊢
    intro k
    rw [q] at k
    have k := Pairs.get A _ _ k
    generalize flatT B T=X1 at f1 k ⊢
    rw [e1] at k
    have k := Every.get M _ _ k
    refine ⟨1+RunWords.ones A+o,X1,1+RunWords.ones A+o+RunWords.ones M+o',flatT B' T,?_,f1,f2,p1⟩
    rw [e2] at s'
    have h : RunWords.size (A++(o,u)::M)=RunWords.size A+(o+u)+RunWords.size M := size_split
    rw [←s] at k
    rw [show i'+1=i+1+u+RunWords.size M+o' by omega]
    exact k
  have bw : Big (runS n ((1,z)::L) e) := big_crit f len pos canon
  refine ⟨r,?_⟩
  apply safe_runs r (by omega) bw
  · intro d k y y' nk d5 dodd k3 kodd a b near four echo front
    by_cases k5 : 5≤k
    · have big := Nat.mul_le_mul_left d k5
      obtain ⟨u,h⟩ := four k5
      have H := here (by omega) h
      rw [show d+d+d+1=3*d+1 by omega] at H
      obtain ⟨_,_,_,_,k,_⟩ := pair (by omega) (by omega) a b (large d d5 dodd (by omega) H)
      exact (k rfl (by omega)).1 (near.imp id (fun h => ⟨by omega,by omega⟩))
    have k3 : k=3 := by omega
    subst k3
    obtain ⟨c,X,c',X',k,f1,f2,p1⟩ := pair (by omega) (by omega) a b (small d d5 dodd (by omega))
    refine (k rfl (by omega)).1 ⟨fol_agr _ _ false _ _ d (d+d) f1 f2 echo,?_⟩
    rcases front with h|h
    · exact Or.inl (fol_agr _ _ false _ _ 0 d F1 f1 (fun j l => by rw [Nat.zero_add];exact h j l))
    right
    have hd := r.one a
    rw [P,h] at p1
    rw [hd] at p1
    simpa using p1.symm
  · intro d k y' nk d5 dodd k3 kodd a0 a b l four
    have z0 : z=d-1 := by
      obtain ⟨pre,o,post,q,s⟩ := a0
      cases pre with
      | nil => simp at q;exact q.1.2
      | cons p pre =>
        have := pos p (by rw [q];simp)
        obtain ⟨p1,p2⟩ := p
        rw [size_cons] at s;simp at this;omega
    by_cases k5 : 5≤k
    · have big := Nat.mul_le_mul_left d k5
      obtain ⟨u,h⟩ := four k5
      have H := here (by omega) h
      rw [show d+d+d+1=3*d+1 by omega] at H
      obtain ⟨_,_,_,_,k,_⟩ := pair (by omega) (by omega) a b (large d d5 dodd (by omega) H)
      exact (k rfl (by omega)).2 ⟨by omega,by omega,by omega⟩
    have k3 : k=3 := by omega
    subst k3
    obtain ⟨_,_,_,_,k,_⟩ := pair (by omega) (by omega) a b (small d d5 dodd (by omega))
    exact (k rfl (by omega)).2 ⟨by omega,by omega,by omega⟩
  · intro k nk k5 kodd h
    have := flat_count k h
    simp at this;omega
  intro n3 a0 a ⟨_,b⟩ ⟨_,c⟩
  have z0 : z=2 := by
    obtain ⟨pre,o,post,q,s⟩ := a0
    cases pre with
    | nil => simp at q;exact q.1.2
    | cons p pre =>
      have := pos p (by rw [q];simp)
      obtain ⟨p1,p2⟩ := p
      rw [size_cons] at s;simp at this;omega
  have t := three z0 n3 (here (by omega) b) (here (by omega) c)
  obtain ⟨pre,o,post,q,s,_⟩ := away (by omega) a
  rw [q] at t
  exact Every.get pre _ _ t s.symm rfl
macro "crunch" : tactic => `(tactic| (
  simp only [Every,Pairs,Here,wrap,flatT,Win,Agr,ne_eq,reduceCtorEq,not_false_eq_true,not_true_eq_false,
    true_and,and_true,false_and,and_false,or_false,false_or,implies_true] <;>
  ((repeat' apply And.intro) <;> (first | trivial | omega))))

/-- `safe_fam f g` proves a family statement `Safe n (runS n [...] e)` by linear arithmetic;
`f`, `g` are the comparison depths for canonicity and for the k=3 letter agreement. -/
macro "safe_fam " f:num g:num : tactic => `(tactic| (
  refine safe_crit $f $g ‹17≤_› ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [RunWords.size,List.map,List.sum_cons,List.sum_nil];omega
  · simp only [pos_cons,pos_nil,and_true];omega
  · simp only [List.length];omega
  · crunch
  · intro d d5 dodd nd;crunch
  · intro d d5 dodd nd;crunch
  · intro z2 n3;crunch))
end Opus01
