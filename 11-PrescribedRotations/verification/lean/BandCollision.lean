import Degree
import SeparationOdd
open DD BandFlow OddOrbit Orbit.Rotation
namespace BandFault
variable {n m : Nat} {hn : 0<n} {x y z : Word n} {a b c d p q : Fin n}

structure Swap (hn : 0<n) (x : Word n) (a b p : Fin n) (s : Nat) : Prop where
  ne : ∀ i, shift hn s i≠i
  orig : shift hn s p=a
  away : p≠b
  same : x p≠x b
  eq : rot hn (changeBit x a) s=changeBit x b

theorem shifted {s : Nat} (e : shift hn s p=a) :
    shift hn s q=a ↔ q=p := by
  rw [←e]
  constructor
  · intro h; simpa only [shift_cancel] using congrArg (shift hn (n-s%n)) h
  · rintro rfl;rfl

theorem flipShift (hn : 0<n) (x : Word n) {s : Nat} (e : shift hn s p=a) :
    rot hn (changeBit x a) s=changeBit (rot hn x s) p := by
  funext q
  change changeBit x a (shift hn s q)=changeBit (rot hn x s) p q
  simp only [changeBit,shifted e];rfl

theorem twice (x : Word n) (p : Fin n) : changeBit (changeBit x p) p=x := by
  funext q; by_cases e : q=p <;> simp [changeBit,e]

theorem make (f : Free hn x) (ne : a≠b)
    (e : rep hn (changeBit x a)=rep hn (changeBit x b)) :
    ∃ p s, Swap hn x a b p s := by
  obtain ⟨s,l,g⟩ := rep_rel e
  have u : s≠0 := by rintro rfl; rw [rot_nil] at g; exact ne (uniqueBit x g)
  have h : ∀ i, shift hn s i≠i := by
    intro i h
    have r := congrArg Fin.val h
    change (s+i.val)%n=i.val at r
    by_cases t : s+i.val<n
    · rw [Nat.mod_eq_of_lt t] at r;omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at r;omega
  let p := shift hn (n-s%n) a
  have r : shift hn s p=a := by
    apply Fin.ext
    change (s+((n-s%n+a.val)%n))%n=a.val
    rw [Nat.add_mod_mod,Nat.mod_eq_of_lt l,←Nat.add_assoc,
      Nat.add_sub_of_le (by omega),Nat.add_mod_left,Nat.mod_eq_of_lt a.isLt]
  have w := g
  rw [flipShift hn x r] at w
  have k : p≠b := by
    intro t
    rw [t] at w
    have := congrArg (fun v => changeBit v b) w
    simp only [twice] at this
    exact u (f _ l this)
  have t := wt_eq e
  have eq : x a=x b := by
    have j := changeWeight x a
    have i := changeWeight x b
    cases v : x a <;> cases y : x b <;> simp [v,y] at j i ⊢ <;> omega
  refine ⟨p,s,h,r,k,?_,g⟩
  have y := congrFun g p
  change changeBit x a (shift hn s p)=changeBit x b p at y
  simp [changeBit,r,k,eq] at y
  rw [y];simp

variable {s t : Nat}
theorem motion (h : Swap hn x a b p s) (v : Bool) (ha : x a=v) (hb : x b=v) (i : Fin n) :
    marker v (x (shift hn s i))+pulse p i=marker v (x i)+pulse b i := by
  have lift {a : Fin n} (e : x a=v) (i : Fin n) :
      marker v (x i)+pulse a i=marker v (changeBit x a i) := by
    by_cases u : i=a
    · subst i;cases g : v <;> simp [marker,changeBit,pulse,e,g]
    simp [pulse,u,changeBit]
  have r := lift ha (shift hn s i)
  simp only [pulse,shifted h.orig] at r
  rw [show changeBit x a (shift hn s i)=changeBit x b i from congrFun h.eq i] at r
  exact r.trans (lift hb i).symm

theorem impact (h : Swap hn x a b p s) (k : Swap hn x c d q t)
    (ab : x a=x b) (cb : x c=x b) (db : x d=x b) (ad : a≠d) (bd : b≠d) :
    p=q ∧ shift hn s b=p := by
  let u i := marker (x b) (x i)
  have rel (i) :
      pulse d i-pulse q i+pulse b (shift hn t i)-pulse p (shift hn t i)=
      pulse b i-pulse p i+pulse d (shift hn s i)-pulse q (shift hn s i) := by
    have com : shift hn s (shift hn t i)=shift hn t (shift hn s i) := by
      apply Fin.ext
      simp only [shift,Nat.add_mod_mod,←Nat.add_assoc,Nat.add_comm s t]
    have h1 := motion h _ ab rfl (shift hn t i)
    rw [com] at h1
    have h2 := motion k _ cb db (shift hn s i)
    have h3 := motion h _ ab rfl i
    have h4 := motion k _ cb db i
    omega
  have g : p=q := by
    apply Classical.byContradiction;intro z
    have l := rel p
    simp [pulse,z,k.ne,h.away,h.orig,ad] at l
    repeat' first | (split at l) | omega
  refine ⟨g,?_⟩
  subst q
  apply Classical.byContradiction;intro z
  have l := rel b
  simp [pulse,z,k.ne,Ne.symm h.away,bd] at l
  repeat' first | (split at l) | omega

theorem lifted (h : Swap hn x a b p s) (i : shift hn s b=p) :
    a ∈ hits hn (changeBit x p) x ∧ b ∈ hits hn (changeBit x p) x := by
  have e := h.eq
  rw [flipShift hn x h.orig] at e
  have w : rot hn x s=changeBit (changeBit x p) b := by
    have g := congrArg (fun y => changeBit y p) e
    simp only [twice] at g
    rw [g]
    funext k; by_cases h : k=b <;> by_cases l : k=p <;> simp [changeBit,h,l] <;> grind
  have fixed : rot hn (changeBit x p) s=changeBit x p := by
    rw [flipShift hn x i,w,twice]
  constructor
  · rw [memHits,←rep_rot (a:=changeBit (changeBit x p) a) s,
      flipShift hn _ h.orig,fixed,twice]
  rw [memHits,←w,rep_rot]

theorem lessFour (len : n=2*m+1) (alt : weight x=m-1 ∨ weight x=m+2)
    (ml : 2≤m) (hn : 0<n) (y : Word n) : (hits hn x y).length ≤ 3 := by
  obtain ⟨k,t,_,e,f,g⟩ := periodCap hn x
  have h := repeated f t
  rw [←e,ones_weight] at h
  have l : t ∣ n := ⟨k,e.trans (Nat.mul_comm _ _)⟩
  have w : t ∣ weight x := ⟨_,h.trans (Nat.mul_comm _ _)⟩
  have r : t ∣ 2*weight x := Nat.dvd_mul_left_of_dvd w _
  have u : t ∣ 3 := by
    rcases alt with a|a
    · rw [show 3=n-2*weight x by omega];exact Nat.dvd_sub l r
    rw [show 3=2*weight x-n by omega];exact Nat.dvd_sub r l
  have := Nat.le_of_dvd (by decide : 0<3) u
  have := g y
  omega

def Inward (m : Nat) (x : Word n) (a : Fin n) :=
  (weight x=m ∧ x a=false) ∨ (weight x=m+1 ∧ x a=true)

/-- The middle rank has at most one repeated pair of inward flips. -/
theorem uniquePair (ml : 2≤m) (len : n=2*m+1) (f : Free hn x)
    (ha : Inward m x a) (hb : Inward m x b) (hc : Inward m x c) (hd : Inward m x d)
    (ab : a≠b) (cd : c≠d)
    (u : rep hn (changeBit x a)=rep hn (changeBit x b))
    (v : rep hn (changeBit x c)=rep hn (changeBit x d)) :
    rep hn (changeBit x a)=rep hn (changeBit x c) := by
  apply Classical.byContradiction;intro bad
  have ac : a≠c := by intro h; rw [h] at bad;contradiction
  have ad : a≠d := by intro h;subst d;exact bad v.symm
  have bc : b≠c := by intro h;subst c;exact bad u
  have bd : b≠d := by intro h;subst d;exact bad (u.trans v.symm)
  obtain ⟨p,s,g⟩ := make f ab u
  obtain ⟨q,t,j⟩ := make f cd v
  have eq {i j} (l : Inward m x i) (k : Inward m x j) : x i=x j := by
    rcases l with l|l <;> rcases k with k|k <;> first | exact l.2.trans k.2.symm | omega
  obtain ⟨rfl,gb⟩ := impact g j (eq ha hb) (eq hc hb) (eq hd hb) ad bd
  have jd := (impact j g (eq hc hd) (eq ha hd) (eq hb hd) (Ne.symm bc) (Ne.symm bd)).2
  obtain ⟨aa,bb⟩ := lifted g gb
  obtain ⟨cc,_⟩ := lifted j jd
  have pp : p ∈ hits hn (changeBit x p) x := memHits.mpr (by rw [twice])
  have nd : [a,b,c,p].Nodup := by
    have w {i} (l : Inward m x i) : i≠p := by rintro rfl;exact g.same (eq l hb)
    simp [ab,ac,bc,w ha,w hb,w hc]
  have h : [a,b,c,p] ⊆ hits hn (changeBit x p) x := by simp [List.cons_subset,aa,bb,cc,pp]
  have size := Flux.sizeBound nd h
  have z : weight (changeBit x p)=m-1 ∨ weight (changeBit x p)=m+2 := by
    have w := changeWeight x p
    have e := g.same
    rcases hb with k|k <;> cases u : x p <;> simp [u,k.2] at w e <;> omega
  have l := lessFour len z ml hn x
  simp only [List.length_cons,List.length_nil] at size
  omega

theorem mask (ml : 2≤m) (len : n=2*m+1) (f : Free hn x) (i : Fin n) :
    ∃ e, ∀ a b, Inward m x a → Inward m x b → a≠e → b≠e →
       rep hn (changeBit x a)=rep hn (changeBit x b) → a=b := by
  by_cases h : ∃ a b, Inward m x a ∧ Inward m x b ∧ a≠b ∧
      rep hn (changeBit x a)=rep hn (changeBit x b)
  · obtain ⟨a,b,ha,hb,ab,u⟩ := h
    refine ⟨a,?_⟩
    intro c d hc hd ca da v
    apply Classical.byContradiction;intro cd
    have q := uniquePair ml len f ha hb hc hd ab cd u v
    let y := changeBit x a
    have hd : [c,d,a].Nodup := by simp [ca,da,cd]
    have e : [c,d,a] ⊆ hits hn x y := by simp [List.cons_subset,memHits,y,←v,←q]
    have l := Flux.sizeBound hd e
    have := hitCap (y:=y) f
    simp at l;omega
  refine ⟨i,?_⟩
  exact fun a b u v _ _ eq => Classical.byContradiction fun ne => h ⟨a,b,u,v,ne,eq⟩

theorem cover (ml : 2≤m) (len : n=2*m+1) (f : Free hn x) (i : Fin n)
    (F : List (Word n)) :
    ∃ L : List (Fin n), L.length≤F.length+1 ∧ ∀ a, Inward m x a →
      (∃ y∈F, rep hn (changeBit x a)=rep hn y) → a∈L := by
  obtain ⟨e,k⟩ := mask ml len f i
  suffices ∃ L : List (Fin n), L.length≤F.length ∧ ∀ a, Inward m x a → a≠e →
      (∃ y∈F, rep hn (changeBit x a)=rep hn y) → a∈L by
    obtain ⟨L,l,q⟩ := this
    refine ⟨e::L,by simp [l],?_⟩
    intro a u h
    by_cases t : a=e
    · simp [t]
    exact .tail _ (q _ u t h)
  induction F with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons y F ih =>
    obtain ⟨L,l,q⟩ := ih
    by_cases t : ∃ a, Inward m x a ∧ a≠e ∧ rep hn (changeBit x a)=rep hn y
    · obtain ⟨a,u,v,w⟩ := t
      refine ⟨a::L,by simp [l],?_⟩
      rintro b h j ⟨z,g,r⟩
      rcases List.mem_cons.mp g with rfl|m
      · rw [k b a h u j v (r.trans w.symm)];simp
      exact .tail _ (q _ h j ⟨z,m,r⟩)
    refine ⟨L,by simp;omega,?_⟩
    rintro b h j ⟨z,g,r⟩
    rcases List.mem_cons.mp g with rfl|m
    · exact False.elim (t ⟨b,h,j,r⟩)
    exact q _ h j ⟨z,m,r⟩
end BandFault
