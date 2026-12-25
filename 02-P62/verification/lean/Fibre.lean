import Schedule
namespace P62
set_option maxHeartbeats 2000000
/- A walk carries a linear functional on arbitrary vertex and label weights.
   Testing it on the singletons counts visits to each vertex and label.
   N = n-1, r is the row and x is the column. -/
abbrev Cost := (Nat → Nat → Int) → (Nat → Int) → Int
inductive Step (N : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
| hor {r x} : 1≤r → r≤N → 1≤x → x≤N → Step N r x r (x+1) x
| vert {r x} : 1≤r → r<N → 1≤x → x≤N+1 → x≠r+1 →
    Step N r x (r+1) x (if x≤r then r+1 else r)
| back {a b c d i} : Step N a b c d i → Step N c d a b i
inductive Path (N : Nat) : Nat → Nat → Nat → Nat → Cost → Prop where
| single {r x} : 1≤r → r≤N → 1≤x → x≤N+1 → Path N r x r x (fun v _ => v r x)
| join {a b c d e f g h i W Z} :
    Path N a b c d W → Step N c d e f i → Path N e f g h Z →
    Path N a b g h (fun v w => W v w + w i + Z v w)
variable {a b c d r x y t N i j l m : Nat} {W Z : Cost}

theorem Path.rev (p : Path N a b c d W) : Path N c d a b W := by
  induction p with
  | single h u e f => exact .single h u e f
  | @join _ _ _ _ _ _ _ _ i w z _ s _ p q =>
    have eq : (fun v f => w v f + f i + z v f) = (fun v f => z v f + f i + w v f) := by
      funext v f;omega
    rw [eq]
    exact q.join s.back p

theorem Path.change (p : Path N a b c d W) (h : ∀ v w, W v w=Z v w) :
    Path N a b c d Z := (show W=Z by funext v w;exact h v w) ▸ p

def pre (r : Nat) (v : Nat → Nat → Int) (w : Nat → Int) : Nat → Int
| 0 => 0
| x+1 => pre r v w x + v r x + w x
def run (r a b : Nat) : Cost := fun v w => pre r v w b - pre r v w a + v r b
def row (N r : Nat) := run r 1 (N+1)
theorem straight (p : 0<r) (q : r≤N) (u : 0<a) (h : a≤b) (e : b≤N+1) :
    Path N r a r b (run r a b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases z : a=b+1
    · subst a;exact (Path.single p q u e).change (by intro v w;simp [run])
    apply ((ih (by omega) (by omega)).join (.hor p q (by omega) (by omega))
      (.single p q (by omega) e)).change
    intro v w;unfold run;rw [pre.eq_2 r v w b];omega

/-- Explicit seven-segment path. The same proof handles the reflected case by
taking the three rows in reverse order. -/
theorem seven (pa : 0<a) (qa : a≤N) (pb : 0<b) (qb : b≤N) (pc : 0<c) (qc : c≤N)
    (z : 0<y) (g : y<x) (h : x≤N)
    (s : Step N a 1 b 1 l) (t' : Step N b (N+1) c (N+1) m)
    (ax : Step N a x b x i) (ax' : Step N a (x+1) b (x+1) i)
    (by' : Step N b y c y j) (by'' : Step N b (y+1) c (y+1) j) :
    Path N a (N+1) c 1 (fun v w =>
      row N a v w + w l + row N b v w + w m + row N c v w +
        2*(w i+w j-w x-w y)) := by
  have A := (straight pa qa (a:=x+1) (by omega) (by omega) (Nat.le_refl (N+1))).rev
  have B := straight pb qb (a:=x+1) (by omega) (by omega) (Nat.le_refl (N+1))
  have C := (straight pc qc (a:=y+1) (by omega) (by omega) (Nat.le_refl (N+1))).rev
  have D := straight pb qb (a:=y+1) (b:=x) (by omega) g (by omega)
  have E := (straight pa qa (a:=1) (b:=x) (by omega) (by omega) (by omega)).rev
  have F := straight pb qb (a:=1) (b:=y) (by omega) (by omega) (by omega)
  have G := (straight pc qc (a:=1) (b:=y) (by omega) (by omega) (by omega)).rev
  apply ((((((A.join ax' B).join t' C).join by''.back D).join ax.back E).join s F).join by' G).change
  intro v w
  unfold row run
  rw [pre.eq_2 a v w x,pre.eq_2 b v w x,pre.eq_2 b v w y,pre.eq_2 c v w y]
  omega

def entry (N r : Nat) := if r%2 ≠ N%2 then N+1 else 1
def turn (N r : Nat) := if r%2 ≠ N%2 then r+1 else r
def costOp (w : Nat → Int) (o : Op) :=
  let (u,x,y) := o
  w (if x<u then u+1 else u) + w (if y<u+1 then u+2 else u+1) - w x - w y

theorem verticals (p : 0<r) (q : r<N) (l : 0<x) (u : x≤N) (a : x≠r) (b : x≠r+1) :
    Step N r x (r+1) x (if x<r then r+1 else r) ∧
    Step N r (x+1) (r+1) (x+1) (if x<r then r+1 else r) := by
  have v := Step.vert p q l (by omega) b
  have w := Step.vert p q (x:=x+1) (by omega) (by omega) (by omega)
  simp only [show (x≤r) ↔ (x<r) by omega] at v
  exact ⟨v,w⟩

theorem leftEnd (p : 0<r) (q : r<N) : Step N r 1 (r+1) 1 (r+1) := by
  simpa [show 1≤r by omega] using Step.vert p q (x:=1) (by omega) (by omega) (by omega)
theorem rightEnd (p : 0<r) (q : r<N) : Step N r (N+1) (r+1) (N+1) r := by
  simpa [show ¬N+1≤r by omega] using Step.vert p q (x:=N+1) (by omega) (by omega) (by omega)

theorem triple (p : 0<r) (q : r+2≤N) (l : 0<x) (u : x≤N) (l' : 0<y) (u' : y≤N)
    (a : x≠r) (b : x≠r+1) (c : y≠r+1) (d : y≠r+2)
    (dir : if r%2 ≠ N%2 then x>y else x<y) :
    Path N r (entry N r) (r+2) (entry N (r+3)) (fun v w =>
      row N r v w + w (turn N r) + row N (r+1) v w + w (turn N (r+1)) +
      row N (r+2) v w + 2*costOp w (r,x,y)) := by
  obtain ⟨a1,a2⟩ := verticals p (show r<N by omega) l u a b
  obtain ⟨b1,b2⟩ := verticals (r:=r+1) (by omega) (show r+1<N by omega) l' u' c d
  unfold entry turn
  split at dir
  · simp only [if_pos (by omega : r%2≠N%2),if_neg (by omega : ¬(r+3)%2≠N%2),
      if_neg (by omega : ¬(r+1)%2≠N%2)]
    exact seven p (by omega) (by omega) (by omega) (by omega) q l' dir u
      (leftEnd p (show r<N by omega)) (rightEnd (r:=r+1) (N:=N) (by omega) (by omega)) a1 a2 b1 b2
  simp only [if_neg (by omega : ¬r%2≠N%2),if_pos (by omega : (r+3)%2≠N%2),
     if_pos (by omega : (r+1)%2≠N%2)]
  apply (seven (by omega) q (by omega) (by omega) p (by omega) l dir u'
    (leftEnd (r:=r+1) (N:=N) (by omega) (by omega)).back (rightEnd p (show r<N by omega)).back
    b1.back b2.back a1.back a2.back).rev.change
  intro v w;unfold costOp;dsimp; rw [show r+1+1=r+2 by rfl];omega

theorem singleRow (p : 0<r) (q : r≤N) :
    Path N r (entry N r) r (entry N (r+1)) (row N r) := by
  have h := straight p q (a:=1) (by omega) (by omega) (Nat.le_refl (N+1))
  unfold entry
  split <;> split <;> first | exact h | exact h.rev | omega

theorem jump (p : 0<r) (q : r<N) :
    Step N r (entry N (r+1)) (r+1) (entry N (r+1)) (turn N r) := by
  unfold entry turn
  split <;> split <;> first | exact leftEnd p q | exact rightEnd p q | omega

def bill (N : Nat) (v : Nat → Nat → Int) (w : Nat → Int) : Nat → Int
| 0 => 0
| r+1 => bill N v w r + row N (r+1) v w + w (turn N (r+1))

def changeBy (L : List Op) (w : Nat → Int) := (L.map (costOp w)).sum
def due (N a b : Nat) (L : List Op) : Cost :=
  fun v w => bill N v w b - bill N v w a - w (turn N b) + 2 * changeBy L w

def Built (N a b : Nat) (L : List Op) :=
  a=b ∧ L=[] ∨ a<b ∧ Path N (a+1) (entry N (a+1)) b (entry N (b+1)) (due N a b L)

theorem pad {L : List Op} (h : Built N (a+1) b L) (bn : b≤N) :
    Built N a b L := by
  rcases h with ⟨rfl,rfl⟩|⟨e,h⟩
  · refine Or.inr ⟨by omega,(singleRow (by omega) bn).change ?_⟩
    intro v w;unfold due;rw [bill.eq_2];simp [changeBy];omega
  refine Or.inr ⟨by omega,?_⟩
  apply ((singleRow (r:=a+1) (N:=N) (by omega) (by omega)).join (jump (by omega) (by omega)) h).change
  intro v w;unfold due;rw [bill.eq_2 N v w a];omega

theorem padding {L : List Op} (h : Built N c b L) (bn : b≤N) (t : a≤c) :
    Built N a b L := by
  induction c with
  | zero => rwa [show a=0 by omega]
  | succ c ih =>
    by_cases f : a=c+1
    · rwa [f]
    exact ih (pad h bn) (by omega)

theorem Fits.build {L : List Op} (p : Fits N b a L) (bn : b≤N) : Built N a b L := by
  induction p with
  | nil t => exact padding (Or.inl ⟨rfl,rfl⟩) bn t
  | @cons a r x y l ar rb X U Y V f g i j d _ ih =>
    have t := triple (r:=r) (by omega) (by omega) X U Y V f g i j d
    apply padding (c:=r-1) _ bn (by omega)
    refine Or.inr ⟨by omega,?_⟩
    rw [Nat.sub_add_cancel (show 1≤r by omega)]
    have eq : ∀ v w, bill N v w r=bill N v w (r-1)+row N r v w+w (turn N r) := by
      cases r with
      | zero => omega
      | succ r => intro v w;rfl
    rcases ih with ⟨z,rfl⟩|⟨h,q⟩
    · subst b
      apply t.change
      intro v w;unfold due; rw [bill.eq_2 N v w (r+1),bill.eq_2 N v w r,eq,show r+1+1=r+2 by rfl]
      simp only [changeBy,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      omega
    apply (t.join (jump (r:=r+2) (by omega) (by omega)) q).change
    intro v w;unfold due
    rw [bill.eq_2 N v w (r+1),bill.eq_2 N v w r,eq,show r+1+1=r+2 by rfl]
    simp only [changeBy,List.map_cons,List.sum_cons]
    omega
