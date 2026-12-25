import Involution
import DoublePaths
namespace Literal
open Eight DD
variable {n : Nat}
theorem sizes (r : Fin n → Fin n) (h : ∀ i, r (r i)=i) (big : 3≤n)
    {s : List (Bits (Fin n))} (t : Transversal (·∈s) (orbit r)) : 3≤s.length := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have other (i j : Fin n) : ∃ k, k≠i ∧ k≠j := by
    by_cases u : a≠i ∧ a≠j
    · exact ⟨a,u⟩
    by_cases v : b≠i ∧ b≠j
    · exact ⟨b,v⟩
    exact ⟨c,by simp [a,b,c,Fin.ext_iff] at *; omega⟩
  obtain ⟨d,u,v⟩ := other a (r a)
  let p := fun i (j : Fin n) => decide (j=i)
  have trans (i : Fin n) : p i ∘ r=p (r i) := by
    funext k
    have f : r k=i ↔ k=r i := ⟨fun e => by rw [← e,h],fun e => by rw [e,h]⟩
    simp [p,f]
  have same (i j : Fin n) (e : p i=p j) : i=j := by
    simpa [p] using congrFun e i
  have opp (i j : Fin n) : inv (p i) ≠ p j := by
    obtain ⟨k,z,w⟩ := other i j
    intro e
    have f := congrFun e k
    simp [p,inv,z,w] at f
  have diff (i j : Fin n) (z : i≠j) (y : Fin n → Bool)
      (l : y=p i ∨ y=inv (p i)) (k : y=p j ∨ y=inv (p j)) : False := by
    rcases l with rfl|rfl <;> rcases k with e|e
    · exact z (same _ _ e)
    · exact opp _ _ e.symm
    · exact opp _ _ e
    apply z
    exact same _ _ (by simpa [inv,funext_iff] using e)
  obtain ⟨x,hx,tx⟩ := t.1 (fun _ => false)
  obtain ⟨y,hy,ty⟩ := t.1 (p a)
  obtain ⟨z,hz,tz⟩ := t.1 (p d)
  have X (i j) : x i=x j := by rcases tx with rfl|rfl|rfl|rfl <;> rfl
  have dist (i) (e : orbit r (p i) x) : False := by
    have k (j) (f : x=p j ∨ x=inv (p j)) : False := by
      obtain ⟨l,g,_⟩ := other j j
      have w := X j l
      rcases f with rfl|rfl <;> simp [p,inv,g] at w
    unfold orbit at e; rw [trans] at e
    rcases e with e|e|e|e
    · exact k i (.inl e.symm)
    · exact k (r i) (.inl e.symm)
    · exact k i (.inr e.symm)
    exact k (r i) (.inr e.symm)
  apply three hx hy hz (by rintro rfl; exact dist _ ty) (by rintro rfl; exact dist _ tz)
  rintro rfl
  have split (i) (e : orbit r (p i) y) :
      (y=p i ∨ y=inv (p i)) ∨ (y=p (r i) ∨ y=inv (p (r i))) := by
    unfold orbit at e; rw [trans] at e; grind
  have w : r d≠a := fun e => v (by rw [← e,h])
  have j : r d≠r a := fun e => u (by rw [← h d,e,h])
  rcases split d tz with l|l <;> rcases split a ty with k|k
  · exact diff _ _ u _ l k
  · exact diff _ _ v _ l k
  · exact diff _ _ w _ l k
  exact diff _ _ j _ l k

theorem several (m f : Nat) (big : 1≤m+f) : (problem m (f+2)).cyclic := by
  let q := extra m f
  have v := ready m f
  have p : ∃ x y, Span q.step q.ordinary x y ∧ q.step y x := by
    unfold q
    cases f with
    | zero =>
      match m with
      | 0 => omega
      | 1 => exact firstLoop
      | k+2 => exact loop k
    | succ l =>
      obtain ⟨x,y,s⟩ := (ready m l).path
      exact ⟨_,_,s.twice (ready m l).symm false,.inl ⟨by simp,rfl⟩⟩
  obtain ⟨x,y,w,a⟩ := p
  obtain ⟨s,d,u,t⟩ := (w.layer false).list
  have b : (fun i => i∈s)=(Eight.fix q).both := funext fun i => propext (u i)
  refine ⟨s,_,_,d,?_,t,.inr ⟨rfl,a⟩⟩
  change Transversal (fun i => i∈s) (RC (Eight.fix q))
  rw [b]
  constructor
  · rintro ⟨c,z⟩
    cases c
    · obtain ⟨w,j,e⟩ := v.repr.1 z
      exact ⟨(false,w),⟨rfl,j⟩,.inl (by simpa [Eight.fix,Eight.R,q] using e)⟩
    obtain ⟨w,j,e⟩ := v.repr.1 (q.neg z)
    exact ⟨(false,w),⟨rfl,j⟩,.inr (by simpa [Eight.fix,Eight.R,q,v.commute] using e)⟩
  rintro ⟨c,z⟩ ⟨b,u⟩ ⟨rfl,j⟩ ⟨rfl,k⟩ h
  have g : Eight.R q z u := by simpa [Eight.fix,RC,Eight.R] using h
  exact congrArg (false,·) (v.repr.2 z u j k g)

theorem tinyN (n : Nat) (pos : 0<n) (r : Fin n → Fin n) (c : fullCycle (model r)) : 3≤n := by
  obtain ⟨s,_,_,l,d,t,_⟩ := c
  by_cases a : 3≤n
  · exact a
  rcases (show n=1 ∨ n=2 by omega) with rfl|rfl
  · have h := noThree (R:=orbit r) (fun x => x 0) (by
      intro x y e
      exact .inl (funext fun i => by rw [show i=0 by omega]; exact e)) t d
    omega
  have h := noThree (R:=orbit r) (fun x => xor (x 0) (x 1)) (by
    intro x y e
    have j : (x 0=y 0 ∧ x 1=y 1) ∨ ((!x 0)=y 0 ∧ (!x 1)=y 1) := by
      cases a : x 0 <;> cases b : x 1 <;> cases c : y 0 <;> cases f : y 1 <;> simp_all
    rcases j with ⟨u,v⟩|⟨u,v⟩
    · left; funext i; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> assumption
    right;right;left;funext i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact u
    exact v) t d
  omega

theorem sameCycle (n : Nat) : fullCycle (strings n) ↔ Cycle n one := by
  constructor
  · rintro ⟨s,u,v,l,d,t,w,a⟩
    exact ⟨s,l,d,t,u,v,List.head?_eq_some_iff.mpr w.cons,
      List.getLast?_eq_some_iff.mpr (Halves.last w),w.walk,a⟩
  rintro ⟨s,l,d,t,u,v,p,q,w,a⟩
  exact ⟨s,u,v,l,d,t,fromWalk p q w,a⟩

/-- The general cyclic criterion. At three coordinates exactly the identity
involution works. For larger n, the path criterion suffices. -/
theorem cyclicInvolution (n : Nat) (pos : 0<n) (r : Fin n → Fin n)
    (h : ∀ i, r (r i)=i) :
    fullCycle (model r) ↔ 3≤n ∧ (n=3 → r=id) ∧ ((∃ i, r i=i) ∨ n%4=2) := by
  obtain ⟨p,q,z,f,g⟩ := splitPairs h _ (rangeDistinct n) (fun _ _ => List.mem_finRange _)
  have len := z.length_eq
  simp only [List.length_append,List.length_reverse,List.length_map,List.length_finRange] at len
  have k : (model r).path ↔ _ := classification n pos r h
  by_cases b : 2≤q.length
  · have a : n=3 → r=id := by
      intro u
      have d : p=[] := List.eq_nil_of_length_eq_zero (by omega)
      funext i
      have t := z.mem_iff.mpr (List.mem_finRange i)
      exact f i (by simpa [d] using t)
    constructor
    · intro c
      refine ⟨tinyN n pos _ c,a,?_⟩
      obtain ⟨s,x,y,_,nd,tr,w,_⟩ := c
      exact k.mp ⟨s,nd,w.walk,tr⟩
    rintro ⟨big,_,_⟩
    match q with
    | [] | [_] => simp at b
    | x::y::q =>
      have j : r ∘ r=id := funext h
      have w := f x (by simp)
      have a : (y::q ++ (p ++ x :: (p.map r).reverse)).Perm (List.finRange n) :=
        (List.perm_middle.append_left (y::q)).trans (List.perm_middle.trans z)
      have v : (p ++ x :: (p.map r).reverse).length=2*p.length+1 := by simp;omega
      have t : (p ++ x :: (p.map r).reverse).map r=(p ++ x :: (p.map r).reverse).reverse := by
        simp [List.map_reverse,List.map_map,j,w]
      obtain ⟨e⟩ := fixedIso p.length _ v t (y::q) (fun i k => f i (List.mem_cons_of_mem _ k))
        (a.nodup_iff.mpr (rangeDistinct n)) (fun i => a.mem_iff.mpr (List.mem_finRange i))
      simp only [List.length_cons] at len
      obtain ⟨s,u,v,d,t,w,l⟩ := e.back.closed (several p.length q.length (by omega))
      exact ⟨s,u,v,sizes r h big t,d,t,w,l⟩
  have u : (p ++ (q ++ (p.map r).reverse)).Perm (List.finRange n) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=p) (l₂:=q) |>.append_right (p.map r).reverse).trans
        (by simpa only [List.append_assoc] using z)
  have j : r ∘ r=id := funext h
  have v : q.map r=q.reverse := by
    match q with
    | [] => rfl
    | [x] => simp [f x (by simp)]
    | _::_::_ => simp at b
  have t : (p ++ (q ++ (p.map r).reverse)).map r=(p ++ (q ++ (p.map r).reverse)).reverse := by
    simp [List.map_reverse,List.map_map,j,v]
  obtain ⟨e⟩ := freeIso _ (u.length_eq.trans List.length_finRange)
    (u.nodup_iff.mpr (rangeDistinct n)) (fun i => u.mem_iff.mpr (List.mem_finRange i)) t
  constructor
  · intro c
    have m := (cyclicClassification n pos).mp ((sameCycle n).mp (isFull e c))
    refine ⟨by omega,by intro;omega,?_⟩
    obtain ⟨s,x,y,_,nd,tr,w,_⟩ := c
    exact k.mp ⟨s,nd,w.walk,tr⟩
  rintro ⟨big,a,w⟩
  have d : n≠3 := by
    intro i
    have v : 0<p.length := by omega
    have l := g _ (List.getElem_mem v)
    rw [a i] at l
    exact l rfl
  have m : (strings n).path ↔ n%4≠0 := neckties n pos
  have r' := m.mp (e.push (k.mpr w))
  exact isFull e.back ((sameCycle n).mpr (allPositive n (by omega) r'))
end Literal
