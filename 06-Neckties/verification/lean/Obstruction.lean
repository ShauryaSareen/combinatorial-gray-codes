import Tally
namespace Eight.Halves
open Count DD
variable {W : Type} {N : W → W} {C : W → Bool}
structure Paint (N : W → W) (C : W → Bool) : Prop where
  inv : ∀ x, N (N x)=x
  changed : ∀ x, N x≠x
  same : ∀ x, C (N x)=C x

namespace Paint
variable (p : Paint N C) {x y z : W × W}

def special (N : W → W) (x : W × W) := x.1=x.2 ∨ N x.1=x.2
noncomputable def orbit (N : W → W) (x : W × W) : List (W × W) := by
  classical
  exact if special N x then [x,neg N x] else [x,x.swap,neg N x,(neg N x).swap]
noncomputable def bonus (N : W → W) (x : W × W) : Int := by
  classical
  exact if special N x then 2 else 0
def sign (C : W → Bool) (x : W × W) : Int := if C x.1=C x.2 then 1 else -1
include p
theorem square (x : W × W) : neg N (neg N x)=x := by simp [neg,p.inv]
theorem sym (e : equiv N x y) : equiv N y x := by
  rcases e with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl (p.square x)))
  exact .inr (.inr (.inr (p.square x)))
theorem chain (e : equiv N x y) (f : equiv N y z) : equiv N x z := by
  cases x
  rcases e with rfl|rfl|rfl|rfl <;> rcases f with rfl|rfl|rfl|rfl <;>
    simp [equiv,neg,p.inv]
theorem mem : y∈orbit N x ↔ equiv N x y := by
  classical
  unfold orbit
  split
  next h =>
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact .inl rfl
      exact .inr (.inr (.inl rfl))
    rcases x with ⟨a,b⟩
    change a=b ∨ N a=b at h
    rcases h with rfl|rfl <;> rintro (rfl|rfl|rfl|rfl) <;> simp [neg,p.inv]
  simp [equiv,eq_comm]
theorem distinct (x : W × W) : (orbit N x).Nodup := by
  classical
  rcases x with ⟨a,b⟩
  have d : a≠N a := Ne.symm (p.changed a)
  have j : b≠N b := Ne.symm (p.changed b)
  unfold orbit
  split
  · simp [neg,d]
  next h =>
    simp only [special,not_or] at h
    have z : N a≠N b := fun e => h.1 (by simpa only [p.inv] using congrArg N e)
    simp [neg,d,j,z,h.1,Ne.symm h.2]
theorem signed (x : W × W) : sum (sign C) (orbit N x) = 4*sign C x-bonus N x := by
  classical
  unfold orbit bonus
  split
  next h =>
    have u : C x.1 = C x.2 := by
      rcases h with h|h
      · rw [h]
      rw [←h,p.same]
    simp [sum,sign,neg,p.same,u]
  simp only [sum,sign,neg,Prod.fst_swap,Prod.snd_swap,p.same]
  by_cases w : C x.1=C x.2
  · simp [w]
  simp [w,Ne.symm w]

theorem expand (l : List (W × W)) :
    sum (sign C) (l.flatMap (orbit N))=4*sum (sign C) l-sum (bonus N) l := by
  induction l with
  | nil => simp [sum]
  | cons a l ih =>
    rw [List.flatMap_cons,cat,p.signed,ih,sum,sum];omega

theorem disj (l : List (W × W)) (nd : l.Nodup)
    (unique : ∀ a b, a∈l → b∈l → equiv N a b → a=b) :
    (l.flatMap (orbit N)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have k := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨p.distinct a,ih k.2 (fun i j u v =>
      unique i j (List.mem_cons_of_mem _ u) (List.mem_cons_of_mem _ v)),?_⟩
    rintro u m w n rfl
    obtain ⟨b,t,g⟩ := List.mem_flatMap.mp n
    have e := unique a b (by simp) (List.mem_cons_of_mem _ t)
      (p.chain (p.mem.mp m) (p.sym (p.mem.mp g)))
    exact k.1 (e.symm ▸ t)

theorem live (f : equiv N x y) (h : special N x) : bonus N y=2 := by
  classical
  rcases x with ⟨a,b⟩
  change a=b ∨ N a=b at h
  rcases h with rfl|rfl <;> rcases f with rfl|rfl|rfl|rfl <;>
    simp [bonus,special,neg,p.inv]

theorem noPath {T : W → W → Prop} (move : ∀ a b, T a b → (!C a)=C b)
    (flip : W → W) (sq : ∀ i, flip (flip i)=i) (opp : ∀ i, (!C i)=C (flip i))
    (a b : W) (dif : a≠b) (other : N a≠b)
    (l : List (W × W)) (d : l.Nodup) (w : Walk (edge T) l)
    (h : Transversal (fun x => x∈l) (equiv N)) : False := by
  classical
  have small : sum (sign C) l≤1 := by
    refine bound (edge T) _ (by intro i;unfold sign;split <;> decide) ?_ l w
    rintro i j (⟨m,n⟩|⟨m,n⟩)
    · simp only [sign,m,←move _ _ n];cases C i.2 <;> cases C j.1 <;> decide
    simp only [sign,m,←move _ _ n];cases C i.1 <;> cases C j.2 <;> decide
  have all : ∀ i, i∈l.flatMap (orbit N) := by
    intro i
    obtain ⟨u,m,n⟩ := h.1 i
    exact List.mem_flatMap.mpr ⟨u,m,p.mem.mpr (p.sym n)⟩
  have eq := cancel (sign C) (fun x => (flip x.1,x.2)) (by intro i;simp [sq])
    (by intro x e;have t : flip x.1=x.1 := congrArg Prod.fst e
        have k := opp x.1;rw [t] at k;simp at k)
    (by intro x;simp only [sign,←opp];cases C x.1 <;> cases C x.2 <;> decide)
    _ (p.disj l d h.2) (fun _ _ => all _)
  rw [p.expand] at eq
  obtain ⟨x,hx,ex⟩ := h.1 (a,a)
  obtain ⟨y,hy,ey⟩ := h.1 (a,N a)
  obtain ⟨z,hz,ez⟩ := h.1 (b,b)
  have u : x≠y := by
    rintro rfl;have := p.chain ex (p.sym ey)
    simp [equiv,neg,p.changed,Ne.symm (p.changed a)] at this
  have v : x≠z := by
    rintro rfl;have := p.chain ex (p.sym ez)
    simp [equiv,neg,dif,other] at this
  have r : y≠z := by
    rintro rfl;have := p.chain ey (p.sym ez)
    simp [equiv,neg,dif,other] at this
  have big := lower (bonus N) (by intro i;unfold bonus;split <;> decide) l hx hy hz u v r
  rw [p.live ex (.inl rfl),p.live ey (.inr rfl),p.live ez (.inl rfl)] at big
  omega
end Paint
theorem negColour (k : Nat) (x : (cube k).W) : (cube k).colour ((cube k).neg x) = !(cube k).colour x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (grow (cube k)).colour ((grow (cube k)).neg x) = !(grow (cube k)).colour x
    rcases x with ⟨a,b,y⟩
    simp only [grow,ih]
    cases a <;> cases b <;> cases (cube k).colour y <;> rfl

def colour (q : Cube) (x : Bool × q.W) := xor x.1 (q.colour x.2)
theorem painted (k : Nat) : Paint (more (cube k).neg) (colour (cube k)) := by
  constructor
  · intro x;simp [more,(negates k).inv]
  · rintro ⟨a,b⟩;simp [more]
  rintro ⟨a,b⟩;simp only [colour,more,negColour]
  cases a <;> cases (cube k).colour b <;> rfl

def Listing (T : W → W → Prop) (N : W → W) :=
  ∃ l, l.Nodup ∧ Walk (edge T) l ∧ Transversal (fun x => x∈l) (equiv N)

theorem forbidden (k : Nat) : ¬Listing (BitStep (cube k).step) (more (cube k).neg) := by
  let q := cube k
  rintro ⟨l,d,w,h⟩
  have c : ∀ a b, BitStep q.step a b → (!colour q a)=colour q b := by
    rintro ⟨a,x⟩ ⟨b,y⟩ (⟨u,v⟩|⟨u,v⟩)
    · change a≠b at u;change x=y at v;subst y
      cases a <;> cases b <;> simp_all [colour]
    change a=b at u;subst b
    have t : (!q.colour x)=q.colour y := (good k).change _ _ v
    simp only [colour,←t];cases a <;> cases q.colour x <;> rfl
  have hh : Paint (more q.neg) (colour q) := painted k
  refine hh.noPath c (fun z => (!z.1,z.2)) (by intro i;simp) ?_ (false,q.zero) (false,q.ones)
    ?_ (by simp [more]) l d w h
  · rintro ⟨a,x⟩;simp only [colour];cases a <;> cases q.colour x <;> rfl
  simp
  intro e
  have g : Good q := good k
  have t := congrArg q.colour e
  rw [g.start,g.finish] at t
  contradiction

theorem twoBits : Listing (fun a b : Bool => a≠b) (!·) := by
  refine ⟨[(false,false),(false,true)],by decide,?_,?_⟩
  · exact (Route.join (Route.one (false,false)) (show edge (fun a b : Bool => a≠b)
      (false,false) (false,true) from .inl ⟨rfl,by decide⟩) (.one _)).walk
  constructor
  · rintro ⟨a,b⟩;cases a <;> cases b
    · exact ⟨_,by simp,.inl rfl⟩
    · exact ⟨_,by simp,.inl rfl⟩
    · exact ⟨_,by simp [neg],.inr (.inr (.inl rfl))⟩
    exact ⟨_,by simp [neg],.inr (.inr (.inl rfl))⟩
  intro a b u v e
  simp at u v
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp [equiv,neg] at *
end Eight.Halves
