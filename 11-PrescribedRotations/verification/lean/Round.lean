import Std
namespace Flux
variable {V : Type}
abbrev Arc (V : Type) := V × V
abbrev Cell (V : Type) := Arc V × Int
def cost (p : V → Int) : List (Cell V) → Int
| [] => 0
| ((x,y),w)::es => w * (p x - p y) + cost p es

theorem cost_perm {L K : List (Cell V)} (h : L.Perm K) (p : V → Int) :
    cost p L = cost p K := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [cost, ih]
  | swap => simp [cost]; omega
  | trans _ _ ih jh => exact ih.trans jh

def Inside (D : Int) (e : Cell V) := 0 < e.2 ∧ e.2 < D
def Legal (D : Int) (L : List (Cell V)) := ∀ e ∈ L, 0 ≤ e.2 ∧ e.2 ≤ D
def Ends (e : Cell V) (x y : V) := e.1=(x,y) ∨ e.1=(y,x)

inductive Trail (D : Int) : List (Cell V) → V → V → Prop where
| done {L x} : Trail D L x x
| add {L E x y z e} : L.Perm (e::E) → Inside D e → Ends e x y →
    Trail D E y z → Trail D L x z

variable {L K : List (Cell V)} {D : Int} {x y z : V}
theorem Trail.perm (h : Trail D L x y) (p : K.Perm L) : Trail D K x y := by
  cases h with
  | done => exact .done
  | add q g b t => exact .add (p.trans q) g b t

theorem Trail.extra (h : Trail D L x y) (e : Cell V) : Trail D (e::L) x y := by
  induction h with
  | done => exact .done
  | @add l a u v w f q i b _ ih =>
    exact .add ((q.cons e).trans (.swap _ _ _)) i b ih

theorem Trail.prepend (h : Trail D L y z) (e : Cell V) (mem : e ∈ L)
    (i : Inside D e) (b : Ends e x y) : Trail D L x z := by
  classical
  suffices ∀ {A u}, Trail D A u z → e ∈ A → Trail D (A.erase e) u z ∨
        Trail D A x z by
    rcases this h mem with g|g
    · exact .add (List.perm_cons_erase mem) i b g
    · exact g
  intro A u t
  clear h
  induction t with
  | done => intro; exact .inl .done
  | @add l a r s w f p k d t ih =>
    intro m
    by_cases he : e=f
    · subst f
      by_cases hz : r=x
      · subst r; exact .inr (.add p k d t)
      have eq : s=x ∨ r=y ∧ s=y := by
        unfold Ends at d b
        rcases b with b|b <;> rcases d with d|d <;> rw [b] at d <;>
          simp at d <;> rcases d with ⟨rfl,rfl⟩ <;> simp_all
      rcases eq with rfl | ⟨rfl,rfl⟩
      · exact .inr ((t.extra e).perm p)
      · exact .inl (t.perm ((List.perm_cons_erase m).symm.trans p).cons_inv)
    · have mf : e ∈ a := (List.mem_cons.mp (p.subset m)).resolve_left he
      rcases ih mf with g|g
      · have q := p.trans (((List.perm_cons_erase mf).cons f).trans (.swap _ _ _))
        exact .inl (.add (((List.perm_cons_erase m).symm.trans q).cons_inv) k d g)
      · exact .inr ((g.extra f).perm p)


abbrev strip (l : List (Cell V)) := l.map Prod.fst

theorem slide (h : Trail D L x y) (ok : Legal D L) :
    ∃ K, Legal D K ∧ (strip K).Perm (strip L) ∧
    ∀ p, cost p K = cost p L + (p x - p y) := by
  induction h with
  | done => exact ⟨_,ok,.refl _,by simp⟩
  | @add A E u v w f q i b _ ih =>
    have tail : Legal D E := fun e m => ok e (q.symm.subset (List.mem_cons_of_mem _ m))
    obtain ⟨K,k,p,c⟩ := ih tail
    obtain ⟨⟨l,r⟩,t⟩ := f
    change 0<t ∧ t<D at i
    have aux (j : Int) (bounds : 0≤j ∧ j≤D)
        (eq : ∀ a : V → Int, j*(a l - a r) = t*(a l - a r) + (a u - a v)) :
        ∃ K, Legal D K ∧ (strip K).Perm (strip A) ∧
          ∀ a, cost a K = cost a A + (a u - a w) := by
      refine ⟨((l,r),j)::K,?_,(p.cons (l,r)).trans (q.symm.map Prod.fst),?_⟩
      · intro e m
        rcases List.mem_cons.mp m with rfl|m
        · exact bounds
        · exact k e m
      · intro a
        rw [cost_perm q a,cost,cost,eq,c];omega
    rcases b with g|g <;> simp at g <;> obtain ⟨rfl,rfl⟩ := g
    · exact aux (t+1) (by omega) (by intro;rw [Int.add_mul, Int.one_mul])
    · exact aux (t-1) (by omega) (by intro;rw [Int.sub_mul, Int.one_mul];omega)

def Whole (D : Int) (L : List (Cell V)) := ∀ p, D ∣ cost p L


theorem reroute {t : Int} (i : 0<t ∧ t<D) (ok : Legal D L)
    (w : Whole D (((x,y),t)::L)) : Trail D L x y := by
  classical
  apply Classical.byContradiction
  intro bad
  let p : V → Int := fun z => if Trail D L z y then 1 else 0
  have aux : ∀ K : List (Cell V), K ⊆ L → D ∣ cost p K := by
    intro K
    induction K with
    | nil => intro;exact Int.dvd_zero _
    | cons c K ih =>
      intro sub
      obtain ⟨⟨a,b⟩,u⟩ := c
      have m := sub List.mem_cons_self
      rw [cost]
      apply Int.dvd_add _ (ih (List.subset_cons_of_subset _ (List.Subset.refl _ ) |>.trans sub))
      have g : 0≤u ∧ u≤D := ok _ m
      by_cases e : u=0
      · simp [e]
      by_cases f : u=D
      · exact ⟨_,by rw [f]⟩
      have i' : Inside D ((a,b),u) := by unfold Inside; simp;omega
      have h : Trail D L a y ↔ Trail D L b y :=
        ⟨fun t => t.prepend _ m i' (.inr rfl),fun t => t.prepend _ m i' (.inl rfl)⟩
      have pe : p a=p b := by simp [p,h]
      simp [pe]
  have d := w p
  rw [cost] at d
  have g := Int.dvd_sub d (aux L (List.Subset.refl _))
  have ex : p x=0 := if_neg bad
  have ey : p y=1 := if_pos .done
  simp [ex,ey] at g
  have h := Int.le_of_dvd i.1 g
  omega

def Binary (D : Int) (L : List (Cell V)) := ∀ e ∈ L, e.2 = 0 ∨ e.2 = D
def Rounded (D : Int) (L : List (Cell V)) :=
  ∃ K, Binary D K ∧ (strip K).Perm (strip L) ∧ ∀ p, cost p K = cost p L

theorem integral (ok : Legal D L) (w : Whole D L) : Rounded D L := by
  induction size : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    cases L with
    | nil => exact ⟨[],by simp [Binary],.refl _,by simp⟩
    | cons c L =>
      obtain ⟨⟨a,b⟩,t⟩ := c
      have h : 0≤t ∧ t≤D := ok _ List.mem_cons_self
      have k : Legal D L := fun e m => ok e (List.mem_cons_of_mem _ m)
      clear ok
      simp only [List.length_cons] at size
      induction q : t.toNat using Nat.strongRecOn generalizing L t with
      | ind s jh =>
        by_cases e : t=0 ∨ t=D
        · have wl : Whole D L := by
            intro p
            have g := w p
            rw [cost] at g
            rcases e with rfl | rfl
            · simpa using g
            · have r := Int.dvd_sub g (Int.dvd_mul_right t (p a - p b))
              simpa [Int.add_comm,Int.add_sub_cancel] using r
          obtain ⟨K,bi,pe,co⟩ := ih L.length (by omega) k wl rfl
          refine ⟨((a,b),t)::K,?_,pe.cons _,?_⟩
          · intro l m
            rcases List.mem_cons.mp m with rfl|m
            · exact e
            · exact bi l m
          · intro p;rw [cost,cost,co]
        · obtain ⟨K,kv,pv,cv⟩ := slide (reroute (by omega) k w) k
          have len : K.length=L.length := by simpa [strip] using pv.length_eq
          have eq : ∀ p, cost p (((a,b),t-1)::K) = cost p (((a,b),t)::L) := by
            intro p;rw [cost,cost,cv,Int.sub_mul,Int.one_mul];omega
          have wk : Whole D (((a,b),t-1)::K) := fun p => by rw [eq];exact w p
          obtain ⟨R,br,pr,cr⟩ := jh (t-1).toNat (by omega) K (t-1) wk (by omega) (by omega) kv rfl
          exact ⟨R,br,pr.trans (pv.cons _),fun p => (cr p).trans (eq p)⟩


def chosen (D : Int) : List (Cell V) → List (Arc V)
| [] => []
| (e,w)::l => if w=D then e::chosen D l else chosen D l

theorem sub (D : Int) (L : List (Cell V)) : (chosen D L).Sublist (strip L) := by
  induction L with
  | nil => exact .slnil
  | cons c L ih =>
    obtain ⟨e,w⟩ := c
    rw [chosen]
    split
    · exact ih.cons₂ e
    · exact ih.cons e

def total (p : V → Int) : List V → Int
| [] => 0
| a::l => p a + total p l

theorem decode (h : Binary D L) (p : V → Int) :
    cost p L = D * (total p ((chosen D L).map Prod.fst) - total p ((chosen D L).map Prod.snd)) := by
  induction L with
  | nil => simp [cost,chosen,total]
  | cons c L ih =>
    obtain ⟨⟨u,v⟩,w⟩ := c
    have g := ih (fun e m => h e (List.mem_cons_of_mem _ m))
    have t : w=0 ∨ w=D := h _ List.mem_cons_self
    rw [cost,chosen,g]
    split
    · next e =>
      simp only [List.map_cons,total,e,Int.mul_sub,Int.mul_add]
      omega
    · next e =>
      simp [t.resolve_right e]

theorem delta [DecidableEq V] (x : V) (l : List V) :
    total (fun a => if a=x then 1 else 0) l = (l.count x : Int) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    by_cases h : a=x <;> simp [total,ih,h] <;> omega

def Demand (A B : List V) (D : Int) (L : List (Cell V)) :=
  ∀ p, cost p L = D * (2 * (total p A - total p B))

theorem readFactor {A B : List V} (hd : 0<D) (dis : ∀ a ∈ A, a ∉ B)
    (nod : (strip L).Nodup) (bip : ∀ e ∈ strip L, e.1 ∈ A ∧ e.2 ∈ B)
    (dem : Demand A B D L) (bi : Binary D K) (pe : (strip K).Perm (strip L))
    (co : ∀ p, cost p K = cost p L) :
    chosen D K ⊆ strip L ∧ (chosen D K).Nodup ∧
    ((chosen D K).map Prod.fst).Perm (A++A) ∧ ((chosen D K).map Prod.snd).Perm (B++B) := by
  classical
  let F := chosen D K
  have su : F ⊆ strip L := (sub D K).subset.trans pe.subset
  have counts (v : V) :
      ((F.map Prod.fst).count v : Int) - ((F.map Prod.snd).count v : Int) =
      2*((A.count v : Int) - (B.count v : Int)) := by
    let p : V → Int := fun a => if a=v then 1 else 0
    have g := (co p).trans (dem p)
    rw [decode bi] at g
    have e := Int.eq_of_mul_eq_mul_left (by omega : D ≠ 0) g
    simpa only [p,delta,F] using e
  refine ⟨su,(sub D K).nodup (pe.nodup_iff.mpr nod),?_⟩
  have help (v : V) : (F.map Prod.fst).count v = (A++A).count v ∧
      (F.map Prod.snd).count v = (B++B).count v := by
    have h := counts v
    rw [List.count_append,List.count_append]
    by_cases a : v ∈ A
    · have b := dis v a
      have f : v ∉ F.map Prod.snd := by
        intro z
        obtain ⟨u,m,rfl⟩ := List.mem_map.mp z
        exact b (bip _ (su m)).2
      have t := mt List.count_pos_iff.mp b
      have j := mt List.count_pos_iff.mp f
      omega
    · have f : v ∉ F.map Prod.fst := by
        intro z
        obtain ⟨u,m,rfl⟩ := List.mem_map.mp z
        exact a (bip _ (su m)).1
      have t := mt List.count_pos_iff.mp a
      have j := mt List.count_pos_iff.mp f
      omega
  exact ⟨List.perm_iff_count.mpr fun v => (help v).1,List.perm_iff_count.mpr fun v => (help v).2⟩
/-- Unit-capacity rounding on a bipartite graph. D is a common denominator. -/
theorem twoFactor {A B : List V} (hd : 0<D) (dis : ∀ a ∈ A, a ∉ B)
    (ok : Legal D L) (nod : (strip L).Nodup)
    (bip : ∀ e ∈ strip L, e.1 ∈ A ∧ e.2 ∈ B) (dem : Demand A B D L) :
    ∃ F : List (Arc V), F ⊆ strip L ∧ F.Nodup ∧
    (F.map Prod.fst).Perm (A++A) ∧ (F.map Prod.snd).Perm (B++B) := by
  classical
  obtain ⟨K,bi,pe,co⟩ := integral ok (fun p => ⟨_,dem p⟩)
  exact ⟨_,readFactor hd dis nod bip dem bi pe co⟩

theorem fill {t : Int} (pos : 0<t) (cap : t≤D) (ok : Legal D L)
    (w : Whole D (((x,y),t)::L)) :
    ∃ K, Binary D K ∧ (strip K).Perm (strip L) ∧
      ∀ p, cost p (((x,y),D)::K) = cost p (((x,y),t)::L) := by
  induction key : (D-t).toNat using Nat.strongRecOn generalizing t L with
  | ind n ih =>
    by_cases e : t=D
    · subst t
      have wl : Whole D L := by
        intro p
        have g := w p
        rw [cost] at g
        have r := Int.dvd_sub g (Int.dvd_mul_right D (p x-p y))
        simpa [Int.add_comm,Int.add_sub_cancel] using r
      obtain ⟨K,b,h,c⟩ := integral ok wl
      exact ⟨K,b,h,fun p => by rw [cost,cost,c]⟩
    have rev : Whole D (((y,x),D-t)::L) := by
      intro p
      have r := Int.dvd_add (Int.dvd_mul_right D (p y-p x)) (w p)
      rw [cost] at r
      rw [cost,show (D-t)*(p y-p x)+cost p L = D*(p y-p x)+(t*(p x-p y)+cost p L) by rw [Int.sub_mul,Int.mul_sub t, Int.mul_sub t];omega]
      exact r
    obtain ⟨K,k,p,c⟩ := slide (reroute (by omega) ok rev) ok
    have eq : ∀ a, cost a (((x,y),t+1)::K) = cost a (((x,y),t)::L) := by
      intro a;rw [cost,cost,c,Int.add_mul,Int.one_mul];omega
    have wk : Whole D (((x,y),t+1)::K) := fun a => by rw [eq];exact w a
    obtain ⟨R,b,h,g⟩ := ih (D-(t+1)).toNat (by omega) (by omega) (by omega) k wk rfl
    exact ⟨R,b,h.trans p,fun a => (g a).trans (eq a)⟩

theorem through {A B : List V} (hd : 0<D) (dis : ∀ a ∈ A, a ∉ B)
    (ok : Legal D L) (nod : (strip L).Nodup)
    (bip : ∀ e ∈ strip L, e.1 ∈ A ∧ e.2 ∈ B) (dem : Demand A B D L)
    {e : Cell V} (me : e∈L) (pos : 0<e.2) :
    ∃ F : List (Arc V), e.1∈F ∧ F ⊆ strip L ∧ F.Nodup ∧
    (F.map Prod.fst).Perm (A++A) ∧ (F.map Prod.snd).Perm (B++B) := by
  classical
  obtain ⟨⟨a,b⟩,t⟩ := e
  have q := List.perm_cons_erase me
  have w : Whole D (((a,b),t)::L.erase ((a,b),t)) :=
    fun p => ⟨_,(cost_perm q.symm p).trans (dem p)⟩
  obtain ⟨K,bi,pe,co⟩ := fill pos (ok _ me).2 (fun v m => ok v (List.erase_subset m)) w
  have br : Binary D (((a,b),D)::K) := by
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact .inr rfl
    · exact bi v m
  have h := readFactor hd dis nod bip dem br ((pe.cons _).trans (q.symm.map Prod.fst))
    (fun p => (co p).trans (cost_perm q.symm p))
  exact ⟨_,by simp [chosen],h⟩
end Flux
