import Narrow
open Flux
namespace Reserve
variable {V : Type} {E F : List (Arc V)} {A B : List V}
abbrev Cut (V : Type) := V → Bool
def val (p : Cut V) (x : V) : Int := if p x then 1 else 0
def meet (p q : Cut V) : Cut V := fun x => p x && q x
def join (p q : Cut V) : Cut V := fun x => p x || q x
def neg (p : Cut V) : Cut V := fun x => !p x
def change (p : Cut V) (e : Arc V) := val p e.1-val p e.2
def step (p : Cut V) (e : Arc V) : Int := if p e.1 && !p e.2 then 1 else 0
def cap (p : Cut V) : List (Arc V) → Int
| [] => 0
| e::l => step p e+cap p l
def net (p : Cut V) : List (Arc V) → Int
| [] => 0
| e::l => change p e+net p l
def diff (A B : List V) (p : Cut V) := total (val p) A-total (val p) B

theorem capSub (E : List (Arc V)) (p q : Cut V) :
    cap (meet p q) E+cap (join p q) E ≤ cap p E+cap q E := by
  induction E with
  | nil => simp [cap]
  | cons e E ih =>
    have : step (meet p q) e+step (join p q) e≤step p e+step q e := by
      cases h : p e.1 <;> cases j : p e.2 <;> cases k : q e.1 <;> cases m : q e.2 <;>
        simp [step,meet,join,h,j,k,m]
    simp only [cap];omega

def Modular (d : Cut V → Int) :=
  (∀ p q, d (meet p q)+d (join p q)=d p+d q) ∧ ∀ p, d (neg p) = -d p

theorem less {d : Cut V → Int} (h : Modular d) (e : Arc V) :
    Modular (fun p => d p-change p e) := by
  constructor
  · intro p q
    have x (a : V) : val (meet p q) a + val (join p q) a=val p a+val q a := by
      cases l : p a <;> cases k : q a <;> simp [val,meet,join,l,k]
    have := h.1 p q
    have := x e.1
    have := x e.2
    simp only [change];omega
  intro p
  have := h.2 p
  have eq (a : V) : val (neg p) a=1-val p a := by
    cases t : p a <;> simp [val,neg,t]
  simp only [change,eq];omega

/-- Cut feasibility for selecting unit arcs. A deletion and a commitment
cannot both fail, since their two tight cuts would contradict submodularity. -/
theorem chooseArcs {d : Cut V → Int} (modu : Modular d)
    (fit : ∀ p, d p ≤ cap p E) :
    ∃ L, L.Sublist E ∧ ∀ p, net p L=d p := by
  classical
  induction E generalizing d with
  | nil =>
    refine ⟨[],.slnil,fun p => ?_⟩
    have a := fit p
    have b := fit (neg p)
    rw [modu.2] at b
    simp only [cap,net] at a b ⊢
    omega
  | cons e E ih =>
    by_cases ok : ∀ p, d p≤cap p E
    · obtain ⟨L,s,g⟩ := ih modu ok
      exact ⟨L,s.cons e,g⟩
    obtain ⟨p,bad⟩ := Classical.not_forall.mp ok
    have h : ∀ q, d q-change q e ≤ cap q E := by
      intro q
      have a := fit p
      have b := fit q
      have c := fit (meet p q)
      have f := fit (join p q)
      have t := capSub E p q
      have r := modu.1 p q
      simp only [cap] at a b c f
      have u : p e.1=true ∧ p e.2=false := by
        cases x : p e.1 <;> cases y : p e.2 <;> simp [step,x,y] at a ⊢ <;> omega
      cases x : q e.1 <;> cases y : q e.2 <;>
        simp [change,val,step,meet,join,x,y,u.1,u.2] at a b c f t r ⊢ <;> omega
    obtain ⟨L,s,g⟩ := ih (less modu e) h
    exact ⟨e::L,s.cons₂ e,fun p => by rw [net,g];omega⟩


theorem balanceMod (same : A.length=B.length) :
    Modular (fun p => 2*diff A B p) := by
  constructor
  · intro p q
    have h (l : List V) : total (val (meet p q)) l+total (val (join p q)) l=
        total (val p) l+total (val q) l := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        have : val (meet p q) a+val (join p q) a=val p a+val q a := by
          cases x : p a <;> cases y : q a <;> simp [val,meet,join,x,y]
        simp only [total];omega
    have := h A
    have := h B
    simp only [diff];omega
  intro p
  have h (l : List V) : total (val (neg p)) l = l.length-total (val p) l := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      have : val (neg p) a=1-val p a := by cases x : p a <;> simp [val,neg,x]
      simp only [total,List.length_cons,Int.natCast_succ];omega
  simp only [diff,h,same];omega

theorem netDef (p : Cut V) (E : List (Arc V)) :
    net p E=cap p E-cap (neg p) E ∧
    net p E=total (val p) (E.map Prod.fst)-total (val p) (E.map Prod.snd) := by
  induction E with
  | nil => simp [net,cap,total]
  | cons e E ih =>
    have u : change p e = step p e-step (neg p) e := by
      cases x : p e.1 <;> cases y : p e.2 <;> simp [change,val,step,neg,x,y]
    have q : change p e = val p e.1-val p e.2 := rfl
    simp only [net,cap,List.map_cons,total];omega

theorem capApp (p : Cut V) (E F : List (Arc V)) :
    cap p (E++F)=cap p E+cap p F := by
  induction E with
  | nil => simp [cap]
  | cons e E ih => rw [List.cons_append,cap,cap,ih,Int.add_assoc]

theorem capBound (p : Cut V) (E : List (Arc V)) : 0≤cap p E ∧ cap p E≤E.length := by
  induction E with
  | nil => simp [cap]
  | cons e E ih =>
    simp only [cap,step,List.length_cons,Int.natCast_succ]
    split <;> omega

theorem netDecode (ns : (A++B).Nodup)
    (bp : ∀ e ∈ F, e.1∈A ∧ e.2∈B) (dem : ∀ p, net p F=2*diff A B p) :
    (F.map Prod.fst).Perm (A++A) ∧ (F.map Prod.snd).Perm (B++B) := by
  classical
  have dis := (List.nodup_append.mp ns).2.2
  have h (v : V) : (F.map Prod.fst).count v=(A++A).count v ∧
      (F.map Prod.snd).count v=(B++B).count v := by
    let p : Cut V := fun u => decide (u=v)
    have k := (netDef p F).2.symm.trans (dem p)
    have eq : val p=fun u => if u=v then 1 else 0 := by funext; simp [p,val]
    simp only [diff,eq,delta] at k
    rw [List.count_append,List.count_append]
    by_cases a : v∈A
    · have b : v∉B := fun m => dis _ a _ m rfl
      have f : v ∉ F.map Prod.snd := by
        intro w
        obtain ⟨_,m,rfl⟩ := List.mem_map.mp w
        exact b (bp _ m).2
      have := mt List.count_pos_iff.mp f
      have := mt List.count_pos_iff.mp b
      omega
    · have f : v ∉ F.map Prod.fst := by
        intro w
        obtain ⟨_,m,rfl⟩ := List.mem_map.mp w
        exact a (bp _ m).1
      have := mt List.count_pos_iff.mp f
      have := mt List.count_pos_iff.mp a
      omega
  exact ⟨List.perm_iff_count.mpr fun v => (h v).1,List.perm_iff_count.mpr fun v => (h v).2⟩

theorem reserve {G : V → V → Prop} {R : List (Arc V)}
    (ns : (A++B).Nodup) (same : A.length=B.length)
    (nd : (R++E).Nodup) (bp : ∀ e ∈ R++E, e.1∈A ∧ e.2∈B ∧ G e.1 e.2)
    (fit : ∀ p, 2*diff A B p + cap (neg p) R ≤ cap p (R++E)) :
    ∃ L, L.Sublist E ∧ Factor A B G (R++L) := by
  let d : Cut V → Int := fun p => 2*diff A B p-net p R
  have modR : Modular d := by
    unfold d
    clear nd bp fit
    induction R with
    | nil => simpa only [net,Int.sub_zero] using balanceMod same
    | cons e R ih =>
      have eq : (fun p => 2*diff A B p-net p (e::R)) =
          fun p => (2*diff A B p-net p R)-change p e := by funext p;rw [net];omega
      rw [eq];exact less ih e
  obtain ⟨L,l,k⟩ := chooseArcs (E:=E) modR (by
    intro p
    have q := fit p
    rw [capApp] at q
    simp only [d,(netDef p R).1];omega)
  have su := l.append_left R
  have u := netDecode (F:=R++L) ns (fun e m => ⟨(bp e (su.subset m)).1,(bp e (su.subset m)).2.1⟩)
    (by intro p;have t := k p
        rw [(netDef p (R++L)).1,capApp,capApp]
        simp only [d,(netDef p R).1,(netDef p L).1] at t;omega)
  exact ⟨L,l,su.nodup nd,u.1,u.2,fun e m => (bp _ (su.subset m)).2.2⟩


/-- A cut lower bound only on balanced cuts suffices. The function W
measures the outgoing weight with D clearing the denominators. -/
structure FlowCuts (A B : List V) (E : List (Arc V)) (D : Int) (W : Cut V → Int) : Prop where
  pos : 0<D
  nonneg : ∀ p, 0≤W p
  support : ∀ p, 0<cap p E → 0<W p
  small : ∀ p, 3*W p ≤ D*cap p E
  balance : ∀ p, W p-W (neg p)=D*diff A B p
  crossing : ∀ p, diff A B p=0 → 0<cap (neg p) E → D≤W p+W (neg p)

theorem twoCut {x y t d k D : Int} (pos : 0<D) (nz : 0≤y)
    (use : 0<k → 0<y) (bound : 3*x≤D*t) (eq : x-y=D*d)
    (cross : d=0 → 0<k → D≤x+y) (nt : 0≤t) (nk : 0≤k) (lim : k≤2) :
    2*d+k≤t := by
  by_cases g : d<0
  · omega
  by_cases z : d=0
  · by_cases a : k=0
    · omega
    have u := cross z (by omega)
    rw [z,Int.mul_zero] at eq
    by_cases l : t≤1
    · have := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt pos)
      rw [Int.mul_one] at this;omega
    omega
  have ge := Int.mul_le_mul_of_nonneg_left (show 1≤d by omega) (Int.le_of_lt pos)
  rw [Int.mul_one] at ge
  by_cases a : k=0
  · by_cases b : t≤2*d
    · have := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt pos)
      rw [Int.mul_left_comm D 2 d] at this;omega
    omega
  have := use (by omega)
  by_cases b : t≤2*d+1
  · have := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt pos)
    rw [Int.mul_add,Int.mul_one,Int.mul_left_comm D 2 d] at this;omega
  omega

theorem reserveTwo {G : V → V → Prop} {R : List (Arc V)} {W : Cut V → Int} {D : Int}
    (ns : (A++B).Nodup) (same : A.length=B.length)
    (nd : (R++E).Nodup) (bp : ∀ e ∈ R++E, e.1∈A ∧ e.2∈B ∧ G e.1 e.2)
    (h : FlowCuts A B (R++E) D W) (lim : R.length ≤ 2) :
    ∃ L, L.Sublist E ∧ Factor A B G (R++L) := by
  apply reserve ns same nd bp
  intro p
  have sub : 0<cap (neg p) R → 0<cap (neg p) (R++E) := by
    intro t
    rw [capApp]
    have := (capBound (neg p) E).1
    omega
  have k := capBound (neg p) R
  exact twoCut h.pos (h.nonneg _) (fun t => h.support _ (sub t)) (h.small p) (h.balance p)
    (fun b t => h.crossing p b (sub t)) (capBound _ _).1 k.1 (by omega)
end Reserve
