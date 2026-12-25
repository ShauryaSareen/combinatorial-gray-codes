import CellChain
import Growth
set_option linter.unusedVariables false
/-! Every offset from closed tours of offset zero that keep one special edge. -/
namespace RowCell
open DD RowPair LocalCube Growth
open scoped Classical
variable {m p n d e q k r s i j h : Nat} {a b u v w x y z : W} {C L : List W}

/-- Rows are the singleton at stream position p-1 on rows m-1, m-1-d, m-1-2d, ..., and zero
elsewhere. d = 1 is the root word. -/
noncomputable def spot (m p d : Nat) : W := fun j =>
  if d ∣ m-1-j%m then single p (j/m) else false

theorem spot_row (mp : 0<m) (rm : r<m) :
    row m (spot m p d) r=if d ∣ m-1-r then single p else zero := by
  have a (j) : (r+m*j)%m=r := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rm]
  have b (j) : (r+m*j)/m=j := by
    rw [Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt rm,Nat.zero_add]
  funext j
  simp only [row,spot,a,b]
  split <;> rfl

theorem single_active (hp : Prime p) (po : p%2=1) : Active p (single p) := by
  have h := (normalized hp po 0).1
  rwa [r0] at h

theorem spot_per (hp : Prime p) (po : p%2=1) (mp : 0<m) : Per (spot m p d) (m*p) := by
  apply per_of_rows mp
  intro r rm
  rw [spot_row mp rm]
  split
  · exact (single_active hp po).1
  rfl

theorem spot_on (hp : Prime p) (po : p%2=1) (mp : 0<m) (rm : r<m) :
    On m p (spot m p d) r ↔ d ∣ m-1-r := by
  unfold On
  rw [spot_row mp rm]
  by_cases h : d ∣ m-1-r
  · rw [if_pos h];exact ⟨fun _ => h,fun _ => single_active hp po⟩
  rw [if_neg h];exact ⟨fun a => absurd a zero_const,fun a => absurd a h⟩

theorem spot_last (hp : Prime p) (po : p%2=1) (mp : 0<m) : On m p (spot m p d) (m-1) :=
  (spot_on hp po mp (by omega)).mpr (by rw [Nat.sub_self];exact Nat.dvd_zero _)

/-- The special cell for d has height m/d. -/
theorem spot_height (hp : Prime p) (po : p%2=1) (mp : 0<m) (dp : 0<d) (dm : d ∣ m) :
    height m p (spot m p d)=m/d := by
  obtain ⟨c,rfl⟩ := dm
  rw [Nat.mul_div_cancel_left _ dp]
  have bound {i} (h : i<c) : d*i+d≤d*c := by
    rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ h
  apply Nat.le_antisymm
  · have h := image_bound (A:=activeRows (d*c) p (spot (d*c) p d)) (B:=List.range c) active_nodup
      (fun r => (d*c-1-r)/d) (by
        intro r hr
        rw [List.mem_range]
        apply Nat.div_lt_of_lt_mul
        omega) (by
        intro r hr s hs e
        obtain ⟨a,b⟩ := mem_active.mp hr
        obtain ⟨a',b'⟩ := mem_active.mp hs
        have u := Nat.div_mul_cancel ((spot_on hp po mp a).mp b)
        have v := Nat.div_mul_cancel ((spot_on hp po mp a').mp b')
        dsimp only at e
        rw [e] at u
        omega)
    rwa [List.length_range] at h
  have h := image_bound (A:=List.range c) (B:=activeRows (d*c) p (spot (d*c) p d)) List.nodup_range
    (fun i => d*c-1-d*i) (by
      intro i hi
      have := bound (List.mem_range.mp hi)
      have l : d*c-1-d*i<d*c := by omega
      refine mem_active.mpr ⟨l,(spot_on hp po mp l).mpr ?_⟩
      rw [show d*c-1-(d*c-1-d*i)=d*i by omega]
      exact Nat.dvd_mul_right _ _) (by
      intro i hi j hj e
      have := bound (List.mem_range.mp hi)
      have := bound (List.mem_range.mp hj)
      dsimp only at e
      exact Nat.eq_of_mul_eq_mul_left dp (by omega))
  rwa [List.length_range] at h

theorem spot_one (hp : Prime p) (po : p%2=1) (mp : 0<m) : spot m p 1=rootWord m p := by
  apply word_ext mp
  intro r rm
  rw [spot_row mp rm,if_pos (Nat.one_dvd _),root_row hp mp rm]

/-- turning the last row of the special word: one flip away from it, and from its d-fold rotation -/
theorem spot_edge (hp : Prime p) (po : p%2=1) (mp : 0<m) :
    Edge (spot m p d) (turn m p (m-1) (spot m p d)) (m*p) :=
  turn_edge hp po mp (by omega) (spot_per hp po mp) (spot_last hp po mp)

theorem spot_contact (hp : Prime p) (po : p%2=1) (mp : 0<m) (dp : 0<d) (dm : d ∣ m) :
    Edge (turn m p (m-1) (spot m p d)) (R (spot m p d) d) (m*p) := by
  have p1 := hp.1
  have p2 : 2<p := by omega
  have rm : m-1<m := by omega
  have dl := Nat.le_of_dvd mp dm
  have wrap : ∀ {r}, r<m → m≤r+d → row m (R (spot m p d) d) r=
      if d ∣ m-1-(r+d-m) then R (single p) 1 else zero := by
    intro r rm h
    have e := row_shift (m:=m) (spot m p d) (r+d-m) 1
    rw [Nat.mul_one,show r+d-m+m=d+r by omega] at e
    rw [row_rot,e,spot_row mp (by omega)]
    split <;> rfl
  apply edge_of_row mp (turn_per hp po mp (spot_per hp po mp) _) ((spot_per hp po mp).rot d) rm
  · rw [turn_row mp rm rm,if_pos rfl,spot_row mp rm,if_pos (by rw [Nat.sub_self];exact Nat.dvd_zero _),
      mate_single hp po,wrap rm (by omega),if_pos (by
        rw [show m-1-(m-1+d-m)=m-d by omega];exact Nat.dvd_sub dm (Nat.dvd_refl d))]
    refine ⟨p-1,by omega,?_,?_⟩
    · simp [doublet,R,single,Nat.mod_eq_of_lt (by omega : p-1<p),show p-2≤p-1 by omega,
        show 1+(p-1)=p by omega];omega
    intro j jp ne
    simp only [doublet,R,single,Nat.mod_eq_of_lt jp,Nat.mod_eq_of_lt (by omega : 1+j<p)]
    apply decide_eq_decide.mpr
    omega
  intro s sm ne
  rw [turn_row mp rm sm,if_neg ne,spot_row mp sm]
  by_cases c : s+d<m
  · rw [row_rot,spot_row mp (by omega)]
    have : d ∣ m-1-s ↔ d ∣ m-1-(d+s) := by
      rw [show m-1-s=m-1-(d+s)+d by omega]
      exact (Nat.dvd_add_iff_left (Nat.dvd_refl d)).symm
    simp only [this]
  have no : ¬d ∣ m-1-s := fun g => by have := Nat.le_of_dvd (by omega) g;omega
  have no2 : ¬d ∣ m-1-(s+d-m) := by
    intro g
    apply no
    have e : m-1-(s+d-m)=m-1-s+(m-d) := by omega
    rw [e] at g
    exact (Nat.dvd_add_iff_left (Nat.dvd_sub dm (Nat.dvd_refl d))).mpr g
  rw [wrap sm (by omega),if_neg no,if_neg no2]

/-- Exchange one live edge for a rotated copy: the offset moves by the rotation. -/
theorem swap (n0 : 0<n) (l : Loop n h x L y) (g : Live h x L y u v) (e : Edge u (R v s) n)
    (pu : Per u n) (pv : Per v n) :
    ∃ x' L' y', Loop n (h+s) x' L' y' ∧ ∀ w, In L' w ↔ In L w := by
  obtain ⟨x1,L1,y1,i,l1,e1,e2,mem,_,_⟩ := Growth.cut n0 l g
  refine ⟨x1,L1,y1,⟨l1.trail,?_,l1.per,l1.sep⟩,mem⟩
  have f := edge_rot n0 pu (pv.rot s) e i
  rw [e1,←rr x1,e2,rr,Nat.add_comm i s,←rr]
  exact f

theorem stream_of_loop (l : Loop n h x L y) (full : ∀ w∈L, Full n w)
    (cov : ∀ w, Full n w → In L w) : StreamTour n h := by
  refine ⟨x,y,L,l.trail,l.close,full,sep_nodup l.sep,?_,cov⟩
  intro v hv w hw i e
  have n0 : 0<n := by obtain ⟨k,h,_⟩ := l.close;omega
  exact sep_eq n0 l.per l.sep hv hw (i:=i) (j:=0) (by rw [r0];exact e)

/-- What the assembly has to supply for one divisor d: a tour of offset zero that uses the edge
from the special word to its turn, in either direction. -/
def Keeps (m p d : Nat) : Prop := ∃ x L y, Loop (m*p) 0 x L y ∧
  LiveS 0 x L y (spot m p d) (turn m p (m-1) (spot m p d)) ∧
  (∀ w∈L, Full (m*p) w) ∧ ∀ w, Full (m*p) w → In L w

theorem full_rot (n0 : 0<n) (f : Full n w) (i) : Full n (R w i) := by
  refine ⟨f.1.rot i,fun j jl e => ?_⟩
  obtain ⟨l,g⟩ := undo_rot n0 f.1 i
  apply f.2 j jl
  have := congrArg (fun z => R z l) e
  dsimp only at this
  rw [rr,Nat.add_comm j l,←rr,g] at this
  exact this

theorem keeps_offset (hp : Prime p) (po : p%2=1) (mp : 0<m) (dp : 0<d) (dm : d ∣ m)
    (t : Keeps m p d) : StreamTour (m*p) d ∨ StreamTour (m*p) (m*p-d) := by
  obtain ⟨x,L,y,l,g,full,cov⟩ := t
  have p1 := hp.1
  have n0 : 0<m*p := Nat.mul_pos mp (by omega)
  have dn : d≤m*p := Nat.le_trans (Nat.le_of_dvd mp dm) (Nat.le_mul_of_pos_right _ (by omega))
  have ps : Per (spot m p d) (m*p) := spot_per hp po mp
  have pt := turn_per hp po mp ps (m-1)
  have c := spot_contact hp po mp dp dm
  have fin : ∀ {s x' L' y'}, Loop (m*p) (0+s) x' L' y' → (∀ w, In L' w ↔ In L w) →
      StreamTour (m*p) s := by
    intro s x' L' y' l' mem
    rw [Nat.zero_add] at l'
    apply stream_of_loop l' _ (fun w f => (mem w).mpr (cov w f))
    intro w hw
    obtain ⟨z,hz,i,rfl⟩ := (mem w).mp ⟨w,hw,0,r0 _⟩
    exact full_rot n0 (full z hz) i
  rcases g with g|g
  · right
    have f := back (edge_rot n0 pt (ps.rot d) c (m*p-d))
    rw [rr,Nat.add_sub_of_le dn,show R (spot m p d) (m*p)=spot m p d from ps] at f
    obtain ⟨_,_,_,l',mem⟩ := swap n0 l g f ps pt
    exact fin l' mem
  left
  obtain ⟨_,_,_,l',mem⟩ := swap n0 l g c pt ps
  exact fin l' mem

theorem keeps_zero (t : Keeps m p d) : StreamTour (m*p) 0 := by
  obtain ⟨x,L,y,l,_,full,cov⟩ := t
  exact stream_of_loop l full cov

/-- All offsets at once. -/
theorem every_offset (hp : Prime p) (po : p%2=1) (t : ∀ d, 0<d → d ∣ p^k → Keeps (p^k) p d)
    (al : a'<p^k*p) : PrimeTracks.Tour (p^k*p) a' := by
  have mp := pow_pos' hp k
  have p1 := hp.1
  have n1 : 1<p^k*p := Nat.lt_of_lt_of_le p1 (Nat.le_mul_of_pos_left _ mp)
  by_cases z : a'=0
  · subst a'
    have h := tour_of_stream n1 (Nat.coprime_one_left _) (keeps_zero (t 1 (by omega) (Nat.one_dvd _)))
    simpa using h
  obtain ⟨d,q,dp,dm,cp,e⟩ := PrimeTracks.gcd_parameters hp (by omega : 0<a') al
  have dn : d ∣ p^k*p := Nat.dvd_trans dm (Nat.dvd_mul_right _ _)
  rcases keeps_offset hp po mp dp dm (t d dp dm) with h|h
  · have g := tour_of_stream n1 cp h
    rwa [e,Nat.mod_eq_of_lt al] at g
  -- offset n-d: multiply the unit by n-1
  have dl : d<p^k*p := Nat.lt_of_le_of_lt (Nat.le_of_dvd mp dm)
    (by have := Nat.mul_lt_mul_of_pos_left p1 mp;rwa [Nat.mul_one] at this)
  have c1 : (p^k*p-1).Coprime (p^k*p) := by
    have a := Nat.gcd_dvd_left (p^k*p-1) (p^k*p)
    have b := Nat.gcd_dvd_right (p^k*p-1) (p^k*p)
    have c := Nat.dvd_sub b a
    rw [show p^k*p-(p^k*p-1)=1 by omega] at c
    exact Nat.eq_one_of_dvd_one c
  have g := tour_of_stream n1 (Nat.Coprime.mul_left cp c1) h
  have r : q*(p^k*p-1)*(p^k*p-d)=a'+p^k*p*(q*(p^k*p-1-d)) := by
    have s : ∀ N, d<N → (N-1)*(N-d)=d+N*(N-1-d) := by
      intro N h
      obtain ⟨t,rfl⟩ : ∃ t, N=d+1+t := ⟨N-d-1,by omega⟩
      rw [show d+1+t-1=d+t by omega,show d+1+t-d=1+t by omega,show d+t-d=t by omega]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    rw [Nat.mul_assoc,s _ dl,Nat.mul_add,e,Nat.mul_left_comm]
  rwa [r,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt al] at g
end RowCell
#print axioms RowCell.every_offset
