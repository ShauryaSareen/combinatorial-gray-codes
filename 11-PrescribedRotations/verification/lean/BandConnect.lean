import BandCollision
import Ladder
import Exist
/-!
Connectivity in the raw lift after arbitrary orbit faults. A connected
predicate is stated by constancy of every two-colouring constant on edges.
A fault is a word, and removes ALL its rotations. No primality assumed.
-/
open DD BandFlow OddOrbit
namespace BandFault
variable {n m r : Nat} {hn : 0<n} {x y z : Word n} {i j : Fin n}
  {F : List (Word n)} {p : Word n → Prop}

def Safe (hn : 0<n) (F : List (Word n)) (x : Word n) :=
   ∀ y ∈ F, rep hn x ≠ rep hn y

def Connected (hn : 0<n) (V : Word n → Prop) :=
  ∀ p : Word n → Prop, (∀ x y, V x → V y → Step hn x y → (p x ↔ p y)) →
    ∀ x y, V x → V y → (p x ↔ p y)

def Middle (hn : 0<n) (m : Nat) (F : List (Word n)) (x : Word n) :=
  band m x ∧ Safe hn F x

def Core (hn : 0<n) (r : Nat) (F : List (Word n)) (x : Word n) :=
  band r x ∧ Safe hn F x ∧ Free hn x

def slots (x : Word n) (b : Bool) := (List.finRange n).filter fun i => x i == b
theorem slot {b : Bool} : i ∈ slots x b ↔ x i=b := by simp [slots,List.mem_finRange]
theorem slotSize (x : Word n) :
    (slots x true).length=weight x ∧ (slots x false).length+weight x=n := by
  have u : slots x true = (List.finRange n).filter x := by simp [slots]
  have v : slots x false = (List.finRange n).filter (Ladder.flipAll x) := by
    apply List.filter_congr; intro i _
    cases h : x i <;> simp [Ladder.flipAll,h]
  rw [u,v]
  exact ⟨rfl,Ladder.wt_neg _⟩

theorem select {b : Bool} {bad : List (Fin n)} (l : bad.length < (slots x b).length) :
    ∃ i, x i=b ∧ i∉bad := by
  apply Classical.byContradiction; intro h
  apply Nat.not_le_of_lt l
  exact Flux.sizeBound (List.filter_sublist.nodup (indices n))
    (fun i mi => Classical.byContradiction fun q => h ⟨i,slot.mp mi,q⟩)

theorem middleFree (len : n=2*m+1) (mx : band m x) : Free hn x := by
  apply Classical.byContradiction; intro h
  obtain ⟨d,g,l,k⟩ := repeats h
  have t : d ∣ 2*weight x := Nat.dvd_mul_left_of_dvd k _
  unfold band at mx
  rcases (show weight x=m ∨ weight x=m+1 by omega) with e|e
  · have := Nat.le_of_dvd (show 0<n-2*weight x by omega) (Nat.dvd_sub l t); omega
  have := Nat.le_of_dvd (show 0<2*weight x-n by omega) (Nat.dvd_sub t l); omega

theorem wtMono (e : ∀ i, x i=true → y i=true) : weight x ≤ weight y :=
  Flux.sizeBound (List.filter_sublist.nodup (indices n)) (fun i h =>
    List.mem_filter.mpr ⟨List.mem_finRange _,e i (List.mem_filter.mp h).2⟩)

theorem gain (ne : x≠y) (le : weight x ≤ weight y) :
    ∃ i, x i=false ∧ y i=true := by
  apply Classical.byContradiction; intro no
  have sub (i) (h : y i=true) : x i=true := by
    cases g : x i
    · exact False.elim (no ⟨i,g,h⟩)
    rfl
  apply ne; funext i
  cases a : x i <;> cases b : y i
  · rfl
  · exact a.symm.trans (sub i b)
  · have g : weight y ≤ weight (changeBit x i) := by
      apply wtMono
      intro j h
      have e : j≠i := fun t => by subst j; simp [b] at h
      simp [changeBit,e,sub j h]
    have := (changeWeight x i).1 a; omega
  rfl

theorem advance (len : n=2*m+1) (mx : band m x) (my : band m y) (ne : x≠y) :
    ∃ i, band m (changeBit x i) ∧ gap y (changeBit x i) < gap y x := by
  obtain ⟨i,g,k⟩ : ∃ i, x i ≠ y i ∧ band m (changeBit x i) := by
    unfold band at *
    by_cases le : weight x≤weight y
    · by_cases lo : weight x=m
      · obtain ⟨i,a,b⟩ := gain ne le
        have := (changeWeight x i).2 a
        exact ⟨i,by simp [a,b],by omega⟩
      obtain ⟨i,a,b⟩ := gain (Ne.symm ne) (by omega)
      have := (changeWeight x i).1 b
      exact ⟨i,by simp [a,b],by omega⟩
    obtain ⟨i,a,b⟩ := gain (Ne.symm ne) (by omega)
    have := (changeWeight x i).1 b
    exact ⟨i,by simp [a,b],by omega⟩
  refine ⟨i,k,?_⟩
  have e : delta y (changeBit x i)=changeBit (delta y x) i := by
    funext j;by_cases w : j=i
    · subst j; cases a : x i <;> cases b : y i <;> simp [delta,changeBit,a,b]
    simp [delta,changeBit,w]
  unfold gap; rw [e]
  have t : delta y x i=true := by
    cases a : x i <;> cases b : y i <;> simp_all [delta]
  exact Nat.lt_of_succ_le (Nat.le_of_eq ((changeWeight _ _).1 t))

theorem initial (hn : 0<n) (len : n=2*m+1) : Connected hn (Middle hn m []) := by
  intro p c x y hx hy
  induction w : gap y x using Nat.strongRecOn generalizing x with
  | ind a ih =>
    by_cases ne : x=y
    · rw [ne]
    obtain ⟨i,b,l⟩ := advance len hx.1 hy.1 ne
    have h : Middle hn m [] (changeBit x i) := ⟨b,by simp [Safe]⟩
    exact (c _ _ hx h (bitEdge _ _ _)).trans (ih _ (by omega : gap y (changeBit x i)<a) _ h rfl)

noncomputable def bad (hn : 0<n) (F : List (Word n)) (x : Word n) :=
  F.flatMap fun y => hits hn x y

theorem badSize (F : List (Word n)) (f : Free hn x) : (bad hn F x).length ≤ 2*F.length := by
  unfold bad; induction F with
  | nil => simp
  | cons y F ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := hitCap (y:=y) f; omega

theorem clean (g : i∉bad hn F x) : Safe hn F (changeBit x i) :=
  fun y hy e => g (List.mem_flatMap.mpr ⟨y,hy,memHits.mpr e⟩)

theorem shortAtMostOne (odd : n%2=1) (a : ¬Free hn (changeBit x i))
    (b : ¬Free hn (changeBit x j)) : i=j := by
  have t : Step hn x (changeBit x i) := bitEdge hn x i
  exact uniqueBit x (separate odd a b (.inr ⟨_,t.back,bitEdge hn x j⟩))

theorem commute (x : Word n) (i j : Fin n) :
    changeBit (changeBit x i) j=changeBit (changeBit x j) i := by
  funext k; by_cases h : k=i <;> by_cases g : k=j <;> simp [changeBit,h,g] <;> grind


def peers (x : Word n) (F : List (Word n)) :=
  F.filter fun y => weight y == weight x
def other (x : Word n) (F : List (Word n)) :=
  F.filter fun y => !(weight y == weight x)

theorem splitSize (x : Word n) (F : List (Word n)) :
    (peers x F).length + (other x F).length=F.length := by
  unfold peers other
  induction F with
  | nil => simp
  | cons y F ih => cases v : weight y == weight x <;> simp [v] <;> omega

theorem covers (miss : ∃ y∈F, rep hn x=rep hn y) :
    ∃ y ∈ peers x F, rep hn x=rep hn y := by
  obtain ⟨y,g,q⟩ := miss
  exact ⟨y,List.mem_filter.mpr ⟨g,beq_iff_eq.mpr (wt_eq q).symm⟩,q⟩

theorem guarded (safe : Safe hn (other x F) y) (diff : weight y ≠ weight x) :
    Safe hn F y := by
  intro u g e
  have h : weight u≠weight x := by rw [←wt_eq e];exact diff
  exact safe u (List.mem_filter.mpr ⟨g,by simp [h]⟩) e
theorem parityStep {x y : Word n} (h : Step hn x y) :
    weight x%2≠weight y%2 := by
  obtain ⟨i,rfl⟩ := bitRecover h
  have p := changeWeight x i
  cases q : x i <;> simp [q] at p <;> omega

theorem shape (len : n=2*m+1) (mx : band m x) (mi : band m (changeBit x i)) :
    (x i=false ∧ weight x=m ∧ weight (changeBit x i)=m+1) ∨
    (x i=true ∧ weight x=m+1 ∧ weight (changeBit x i)=m) := by
  unfold band at *
  have q := changeWeight x i
  cases w : x i <;> simp [w] at * <;> omega


theorem shield (ml : 2≤m) (len : n=2*m+1) (miss : ∃ y∈F, rep hn x=rep hn y)
    (mx : band m x) (mi : band m (changeBit x i)) :
    ∃ L : List (Fin n), L.length ≤ (peers x F).length ∧ ∀ s, s∉L → x s=!(x i) →
      weight (changeBit (changeBit x i) s)=weight x ∧ Safe hn F (changeBit (changeBit x i) s) := by
  have a := shape len mx mi
  obtain ⟨L,l,w⟩ := cover ml len (middleFree (hn:=hn) len mi) i (peers x F)
  have ok : Inward m (changeBit x i) i := by
    unfold Inward
    rcases a with h|h <;> simp [changeBit,h.1,h.2.2]
  have im : i∈L := w _ ok (by rw [twice];exact covers miss)
  refine ⟨L.erase i,by rw [List.length_erase_of_mem im]; omega,?_⟩
  intro s k g
  have si : s≠i := by intro h; subst s;simp at g
  have v : changeBit x i s=!(x i) := by simp [changeBit,si,g]
  have q : Inward m (changeBit x i) s := by
    unfold Inward
    rcases a with h|h <;> simp [v,h.1,h.2.2]
  have r : weight (changeBit (changeBit x i) s)=weight x := by
    have t := changeWeight (changeBit x i) s
    rw [v] at t
    rcases a with h|h <;> simp [h.1] at t <;> omega
  refine ⟨r,?_⟩
  intro y my e
  have wy := (wt_eq e).symm.trans r
  exact k ((List.mem_erase_of_ne si).mpr
    (w s q ⟨y,List.mem_filter.mpr ⟨my,beq_iff_eq.mpr wy⟩,e⟩))

theorem detour (ml : 2≤m) (miss : ∃ y∈F, rep hn x=rep hn y) (len : n=2*m+1) (lim : 2*F.length<m)
    (c : ∀ x y, Middle hn m F x → Middle hn m F y → Step hn x y → (p x ↔ p y))
    (mx : band m x) (mi : Middle hn m F (changeBit x i))
    (mj : Middle hn m F (changeBit x j))
    (free : Free hn (changeBit (changeBit x i) j)) :
    p (changeBit x i) ↔ p (changeBit x j) := by
  by_cases e : i=j
  · rw [e]
  have a := shape len mx mi.1
  have b := shape len mx mj.1
  obtain ⟨L,l,u⟩ := shield ml len miss mx mi.1
  obtain ⟨M,t,v⟩ := shield ml len miss mx mj.1
  let z := changeBit (changeBit x i) j
  obtain ⟨s,h,k⟩ := select (x:=x) (b:=!(x i)) (bad:=L++M++bad hn (other x F) z) (by
    rw [List.length_append,List.length_append]
    have := badSize (other x F) free
    have := splitSize x F
    have := slotSize x
    rcases a with a|a <;> rw [a.1] <;> simp <;> unfold z <;> omega)
  simp only [List.mem_append,not_or] at k
  have si : s≠i := by intro z; subst s; cases g : x i <;> simp [g] at h
  have sj : s≠j := by
    intro z; subst s
    rcases a with a|a <;> rcases b with b|b <;> simp [a.1,b.1] at h <;> omega
  obtain ⟨ai,a1⟩ := u s k.1.1 h
  obtain ⟨bj,b1⟩ := v s k.1.2 (by
    rcases a with a|a <;> rcases b with b|b <;> simp [a.1,b.1] at h ⊢ <;> omega)
  have c1 : Safe hn F (changeBit (changeBit (changeBit x i) j) s) := by
    apply guarded (x:=x) (clean k.2)
    rw [commute _ j s]
    have g := changeWeight (changeBit (changeBit x i) s) j
    rw [ai] at g
    cases q : changeBit (changeBit x i) s j <;> simp [q] at g <;> omega
  have A : Middle hn m F (changeBit (changeBit x i) s) :=
    ⟨by unfold band;rw [ai];exact mx,a1⟩
  have B : Middle hn m F (changeBit (changeBit x j) s) :=
    ⟨by unfold band;rw [bj];exact mx,b1⟩
  have C : Middle hn m F (changeBit (changeBit (changeBit x i) j) s) := by
    refine ⟨?_,c1⟩
    rw [commute _ j s]
    have t := changeWeight (changeBit (changeBit x i) s) j
    have g : changeBit (changeBit x i) s j=x j := by simp [changeBit,Ne.symm sj,Ne.symm e]
    rw [g,ai] at t
    unfold band
    rcases b with b|b <;> simp [b.1] at t <;> omega
  have u1 := c _ _ mi A (bitEdge _ _ s)
  have u2 := c _ _ A C (by rw [commute _ j s]; exact bitEdge _ _ j)
  have u3 := c _ _ B C (by rw [commute x i j,commute _ i s]; exact bitEdge _ _ i)
  have u4 := c _ _ mj B (bitEdge _ _ s)
  exact (u1.trans u2).trans (u4.trans u3).symm

theorem bypass (miss : ∃ y∈F, rep hn x=rep hn y) (ml : 2≤m) (len : n=2*m+1) (lim : 2*F.length<m)
    (c : ∀ x y, Middle hn m F x → Middle hn m F y → Step hn x y → (p x ↔ p y))
    (mx : band m x) (my : Middle hn m F y) (mz : Middle hn m F z)
    (a : Step hn x y) (b : Step hn x z) : p y ↔ p z := by
  obtain ⟨i,rfl⟩ := bitRecover a
  obtain ⟨j,rfl⟩ := bitRecover b
  by_cases h : Free hn (changeBit (changeBit x i) j)
  · exact detour ml miss len lim c mx my mz h
  by_cases e : i=j
  · rw [e]
  obtain ⟨k,w,v⟩ := select (x:=x) (b:=x i) (bad:=i::j::bad hn (other x F) x) (by
    rw [List.length_cons,List.length_cons]
    have := badSize (other x F) (middleFree (hn:=hn) len mx)
    obtain ⟨_,py,_⟩ := covers miss
    have := List.length_pos_of_mem py
    have := splitSize x F
    have := slotSize x
    rcases shape len mx my.1 with t|t <;> rw [t.1] <;> omega)
  simp only [List.mem_cons,not_or] at v
  have mk : Middle hn m F (changeBit x k) := by
    refine ⟨?_,guarded (clean v.2.2) ?_⟩
    have g := changeWeight x k
    rw [w] at g
    unfold band
    rcases shape len mx my.1 with l|l <;> simp [l.1] at g <;> omega
    have u := changeWeight x k
    cases q : x k <;> simp [q] at u <;> omega
  have first : Free hn (changeBit (changeBit x i) k) := by
    apply Classical.byContradiction; intro f
    exact v.2.1 (shortAtMostOne (by omega) f h)
  rw [commute x i j] at h
  have second : Free hn (changeBit (changeBit x j) k) := by
    apply Classical.byContradiction; intro f
    exact v.1 (shortAtMostOne (by omega) f h)
  exact (detour ml miss len lim c mx my mk first).trans (detour ml miss len lim c mx mz mk second).symm

theorem middleConnected (hn : 0<n) (ml : 2≤m) (len : n=2*m+1)
    (lim : 2*F.length<m) : Connected hn (Middle hn m F) := by
  induction F with
  | nil => exact initial hn len
  | cons v F ih =>
    have small : 2*F.length<m := by rw [List.length_cons] at lim; omega
    intro p c x y hx hy
    let q := fun a => (Middle hn m (v::F) a ∧ p a) ∨
      (¬Middle hn m (v::F) a ∧ ∃ t, Middle hn m (v::F) t ∧ Step hn a t ∧ p t)
    have keep {a} (h : Middle hn m (v::F) a) : q a ↔ p a := by simp [q,h]
    have via {a b} (ma : Middle hn m F a) (mb : Middle hn m (v::F) b)
        (s : Step hn a b) : q a ↔ q b := by
      rw [keep mb]
      by_cases h : Middle hn m (v::F) a
      · rw [keep h,c _ _ h mb s]
      have miss : ∃ y∈v::F, rep hn a=rep hn y := by
        apply Classical.byContradiction;intro bad
        exact h ⟨ma.1,fun y e g => bad ⟨y,e,g⟩⟩
      constructor
      · rintro (⟨z,_⟩|⟨_,t,g,e,u⟩)
        · contradiction
        exact (bypass miss ml len lim c ma.1 g mb e s).mp u
      exact fun u => .inr ⟨h,b,mb,s,u⟩
    have missing {a} (ma : Middle hn m F a) (no : ¬Middle hn m (v::F) a) :
        weight a=weight v := by
      apply wt_eq (hn:=hn)
      apply Classical.byContradiction; intro ne
      exact no ⟨ma.1,fun b g => (List.mem_cons.mp g).elim (fun e => e.symm ▸ ne) (ma.2 b)⟩
    have edge : ∀ a b, Middle hn m F a → Middle hn m F b → Step hn a b → (q a ↔ q b) := by
      intro a b ma mb s
      by_cases h : Middle hn m (v::F) a
      · exact (via mb h s.back).symm
      by_cases g : Middle hn m (v::F) b
      · exact via ma g s
      exact False.elim (parityStep s (by rw [missing ma h,missing mb g]))
    have prev {a} (h : Middle hn m (v::F) a) : Middle hn m F a :=
      ⟨h.1,fun t e => h.2 t (.tail _ e)⟩
    exact (keep hx).symm.trans ((ih small q edge x y (prev hx) (prev hy)).trans (keep hy))

theorem findGood {b : Bool} (odd : n%2=1) (f : Free hn x)
    (bound : 2*F.length+1 < (slots x b).length) :
    ∃ i, x i=b ∧ Safe hn F (changeBit x i) ∧ Free hn (changeBit x i) := by
  have l := badSize F f
  by_cases d : ∃ j, ¬Free hn (changeBit x j)
  · obtain ⟨j,u⟩ := d
    obtain ⟨i,g,m⟩ := select (x:=x) (b:=b) (bad:=j::bad hn F x)
      (by rw [List.length_cons];omega)
    simp only [List.mem_cons,not_or] at m
    exact ⟨i,g,clean m.2,Classical.byContradiction (fun h => m.1 (shortAtMostOne odd h u))⟩
  obtain ⟨i,g,m⟩ := select (x:=x) (b:=b) (bad:=bad hn F x) (by omega)
  exact ⟨i,g,clean m,Classical.byContradiction (fun h => d ⟨i,h⟩)⟩

theorem toMiddle (len : n=2*m+1) (lim : 2*F.length<m)
    (c : ∀ x y, Core hn r F x → Core hn r F y → Step hn x y → (p x ↔ p y))
    (hx : Core hn r F x) : ∃ y, Middle hn m F y ∧ (p x ↔ p y) := by
  induction eq : (m-weight x)+(weight x-(m+1)) using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases h : band m x
    · exact ⟨x,⟨h,hx.2.1⟩,Iff.rfl⟩
    have a := hx.1
    unfold band at h a
    have aux := slotSize x
    obtain ⟨i,s,f,v⟩ : ∃ i, Safe hn F (changeBit x i) ∧ Free hn (changeBit x i) ∧
        ((weight x<m ∧ weight (changeBit x i)=weight x+1) ∨
        (m+1<weight x ∧ weight (changeBit x i)+1=weight x)) := by
      by_cases b : weight x<m
      · obtain ⟨i,g,s,f⟩ := findGood (F:=F) (b:=false) (by omega) hx.2.2 (by omega)
        exact ⟨i,s,f,.inl ⟨b,((changeWeight x i).2 g).symm⟩⟩
      obtain ⟨i,g,s,f⟩ := findGood (F:=F) (b:=true) (by omega) hx.2.2 (by omega)
      exact ⟨i,s,f,.inr ⟨by omega,(changeWeight x i).1 g⟩⟩
    have k : Core hn r F (changeBit x i) := ⟨by unfold band;omega,s,f⟩
    obtain ⟨y,my,py⟩ := ih _ (by omega :
      (m-weight (changeBit x i))+(weight (changeBit x i)-(m+1))<t) k rfl
    exact ⟨y,my,(c _ _ hx k (bitEdge _ _ i)).trans py⟩

/-- Unconditional for all odd lengths at least five and every symmetric band.
The raw words of full period remain connected after deleting any k masks of
whole orbits with 2k<m. A colouring need not be rotation-invariant. -/
theorem robust (hn : 0<n) (ml : 2≤m) (len : n=2*m+1) (width : r≤m)
    (lim : 2*F.length<m) : Connected hn (Core hn r F) := by
  intro p c x y hx hy
  obtain ⟨u,mu,pu⟩ := toMiddle len lim c hx
  obtain ⟨v,mv,pv⟩ := toMiddle len lim c hy
  have incl {a} (ma : Middle hn m F a) : Core hn r F a := by
    have g := ma.1
    unfold band at g
    exact ⟨by unfold band;omega,ma.2,middleFree len ma.1⟩
  have e := middleConnected hn ml len lim p
    (fun _ _ i j h => c _ _ (incl i) (incl j) h) u v mu mv
  exact pu.trans (e.trans pv.symm)

theorem middleMove (hn : 0<n) (len : n=2*m+1) (lim : 2*F.length<m)
    (mx : band m x) : ∃ y, Middle hn m F y ∧ Step hn x y := by
  let b := decide (weight x=m+1)
  have l : 2*F.length < (slots x b).length := by
    have t := slotSize x
    unfold band at mx
    by_cases e : weight x=m+1
    · rw [show b=true from decide_eq_true e];omega
    rw [show b=false from decide_eq_false e];omega
  obtain ⟨i,g,s⟩ := select (Nat.lt_of_le_of_lt (badSize F (middleFree (hn:=hn) len mx)) l)
  refine ⟨_,⟨?_,clean s⟩,bitEdge _ _ i⟩
  have c := changeWeight x i
  unfold band at *
  rw [g] at c
  by_cases e : weight x=m+1 <;> simp [b,e] at c <;> omega

inductive Reach (hn : 0<n) (V : Word n → Prop) (a : Word n) : Word n → Prop
  | refl : V a → Reach hn V a a
  | follow {u v} : Reach hn V a u → V v → Step hn u v → Reach hn V a v

/-- Strong form with an actual surviving edge and inductively generated paths. -/
theorem robustCore (hn : 0<n) (ml : 2≤m) (len : n=2*m+1) (width : r≤m)
    (lim : 2*F.length<m) :
    (∃ x y, Core hn r F x ∧ Core hn r F y ∧ Step hn x y) ∧
    (∀ x y, Core hn r F x → Core hn r F y → Reach hn (Core hn r F) x y) := by
  constructor
  · obtain ⟨x,_,b,_,_⟩ := firstEdge hn (by omega : 2*m<n)
    obtain ⟨u,c,_⟩ := middleMove hn len lim b
    obtain ⟨v,d,s⟩ := middleMove hn len lim c.1
    have incl {a} (ma : Middle hn m F a) : Core hn r F a := by
      have g := ma.1
      unfold band at g
      exact ⟨by unfold band;omega,ma.2,middleFree len ma.1⟩
    exact ⟨u,v,incl c,incl d,s⟩
  intro x y hx hy
  have h := robust hn ml len width lim (Reach hn (Core hn r F) x)
    (fun _ _ a b s => ⟨fun t => .follow t b s,fun t => .follow t a s.back⟩) x y hx hy
  exact h.mp (.refl hx)

end BandFault
