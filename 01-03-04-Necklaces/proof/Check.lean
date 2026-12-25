import Switch
namespace Check
open Flux DD
variable {n r : Nat} {hn : 0<n}

def bits (n t : Nat) : Word n := fun i => t.testBit i.val
def pack : Nat → W → Nat
| 0, _ => 0
| k+1, f => (f 0).toNat + 2*pack k (fun i => f (i+1))

theorem unpack (k : Nat) (f : W) :
    pack k f < 2^k ∧ ∀ i, i<k → (pack k f).testBit i=f i := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    obtain ⟨l,g⟩ := ih (fun i => f (i+1))
    rw [pack,Nat.pow_succ]
    constructor
    · cases f 0 <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
    intro i u
    cases i with
    | zero => rw [Nat.testBit_zero];cases f 0 <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ]
      have e : ((f 0).toNat+2*pack k (fun j => f (j+1)))/2=pack k (fun j => f (j+1)) := by
        cases f 0 <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
      rw [e];exact g _ (by omega)

def enc (hn : 0<n) (x : Word n) := pack n (stream hn x)
theorem inverse (hn : 0<n) (x : Word n) : bits n (enc hn x)=x := by
  funext i
  exact ((unpack n (stream hn x)).2 i.val i.isLt).trans
    (by simp [stream,Nat.mod_eq_of_lt i.isLt])

def valid (hn : 0<n) (r x : Nat) : Bool :=
  let a := bits n x
  decide (r ≤ weight a ∧ weight a ≤ n-r) &&
  (List.range n).all (fun i => decide (x ≤ enc hn (rot hn a i)))

def mask : List Nat → Nat
| [] => 0
| x::l => (2^x) ||| mask l

theorem mask_mem (l : List Nat) (i : Nat) : (mask l).testBit i=true ↔ i∈l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih => rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=a)]

def cover (hn : 0<n) (r : Nat) (S : List Nat) (m : Nat) : Bool :=
  let allRot := S.flatMap fun x => (List.range n).map (fun i => enc hn (rot hn (bits n x) i))
  (mask allRot == m) && (List.range (2^n)).all fun i =>
    let k := weight (bits n i)
    k < r || n-r < k || m.testBit i

theorem nodupBy {α β : Type} {l : List α} {f : α → β} (h : l.Nodup)
    (u : ∀ x ∈ l, ∀ y ∈ l, f x=f y → x=y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih t (fun x m y g => u x (by simp [m]) y (by simp [g]))⟩
    intro m
    obtain ⟨x,z,w⟩ := List.mem_map.mp m
    exact n ((u x (by simp [z]) a List.mem_cons_self w) ▸ z)

theorem spans {S : List Nat} (nd : S.Nodup) (v : S.all (valid hn r)) {m : Nat} (c : cover hn r S m) :
    Spans hn r (S.map (bits n)) := by
  simp only [List.all_eq_true,valid,Bool.and_eq_true,decide_eq_true_eq,List.mem_range] at v
  have le (x y : Nat) (m : x∈S) (e : rep hn (bits n x)=rep hn (bits n y)) (b : y<2^n) :
      x ≤ y := by
    obtain ⟨k,g,h⟩ := rep_rel e
    have u := (v _ m).2 k g
    rw [h] at u
    have encBits : ∀ k t : Nat, t<2^k → pack k t.testBit=t := by
      intro k
      induction k with
      | zero => simp [pack]
      | succ k ih =>
        intro t l
        rw [Nat.pow_succ] at l
        rw [pack,show (fun i => t.testBit (i+1))=(t/2).testBit by funext;rw [Nat.testBit_succ],
          ih _ (by omega),Nat.testBit_zero]
        by_cases a : t%2=1 <;> simp [a] <;> omega
    have eq : ∀ k, k≤n → pack k (stream hn (bits n y))=pack k y.testBit := by
      suffices ∀ k (p q : W), (∀ i, i<k → p i=q i) → pack k p=pack k q by
        intro k w; apply this
        intro i l;simp [stream,bits,Nat.mod_eq_of_lt (show i<n by omega)]
      intro k
      induction k with
      | zero => simp [pack]
      | succ k ih =>
        intro p q l
        rw [pack,pack,l 0 (by omega),ih _ (fun i => q (i+1)) (fun i m => l (i+1) (by omega))]
    unfold enc at u
    rwa [eq n (by omega),encBits _ _ b] at u
  have lt (x : Nat) (m : x ∈ S) : x < 2^n :=
    Nat.lt_of_le_of_lt ((v _ m).2 0 hn) (unpack _ _).1
  refine ⟨?_,?_,?_⟩
  · rw [List.map_map]
    apply nodupBy nd
    intro x m y l e
    exact Nat.le_antisymm (le x y m e (lt _ l)) (le y x l (Eq.symm e) (lt _ m))
  · intro a m
    obtain ⟨x,l,rfl⟩ := List.mem_map.mp m
    exact (v _ l).1
  · intro a u
    obtain ⟨hm,ok⟩ := Bool.and_eq_true _ _ |>.mp c
    have z := List.all_eq_true.mp ok (enc hn a) (List.mem_range.mpr (unpack _ _).1)
    rw [← beq_iff_eq.mp hm] at z
    simp only [inverse,Bool.or_eq_true,decide_eq_true_eq,mask_mem] at z
    unfold band at u
    have m := z.resolve_left (by omega)
    obtain ⟨x,l,t⟩ := List.mem_flatMap.mp m
    obtain ⟨i,_,e⟩ := List.mem_map.mp t
    have g := congrArg (bits n) e
    rw [inverse,inverse] at g
    rw [←g,rep_rot]
    exact List.mem_map_of_mem (List.mem_map_of_mem l)

theorem oneEdge {x y : W} (k : Nat) :
    (dist x y k=0 → EqP x y k) ∧ (dist x y k=1 → Edge x y k) := by
  induction k with
  | zero => simp [dist,EqP]
  | succ k ih =>
    rw [dist]
    constructor
    · intro h i l
      by_cases t : x k=y k
      · rw [if_pos t] at h
        by_cases w : i=k
        · exact w.symm ▸ t
        exact ih.1 (by omega) i (by omega)
      rw [if_neg t] at h
      omega
    intro h
    by_cases t : x k=y k
    · rw [if_pos t] at h
      obtain ⟨i,l,m,s⟩ := ih.2 (by omega)
      refine ⟨i,by omega,m,fun j u v => ?_⟩
      by_cases w : j=k
      · exact w.symm ▸ t
      exact s j (by omega) v
    rw [if_neg t] at h
    exact ⟨k,by omega,t,fun j u v => ih.1 (by omega) j (by omega)⟩

def edgeOK (hn : 0<n) (e : Arc Nat) : Bool :=
  (List.range n).any fun i => hamming hn (bits n e.1) (rot hn (bits n e.2) i) == 1

def grow (T : List (Arc Nat)) : List Nat → Bool
| [] => false
| [_] => true
| x::y::l => ((y::l).any fun z => T.contains (x,z) || T.contains (z,x)) && grow T (y::l)

theorem growOk {T : List (Arc Nat)} {L : List Nat} (g : grow T L) : Joined L T := by
  suffices ∀ p : Nat → Prop, Closed p T → ∀ u ∈ L, ∀ v ∈ L, p u ↔ p v from
    fun p c u a v b => (this p c u a v b).mp
  intro p c
  induction L with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [grow,Bool.and_eq_true,List.any_eq_true] at g
      obtain ⟨⟨z,m,s⟩,w⟩ := g
      have q : p a ↔ p z := by
        simp only [Bool.or_eq_true,List.contains_iff_mem] at s
        rcases s with s|s
        · exact c _ s
        · exact (c _ s).symm
      have r (u : Nat) (t : u∈a::b::l) : p u ↔ p z := by
        rcases List.mem_cons.mp t with rfl|t
        · exact q
        exact ih w _ t _ m
      exact fun u h v k => (r u h).trans (r v k).symm

def arc (n : Nat) (e : Arc Nat) : Arc (Word n) := (bits n e.1,bits n e.2)

theorem mapped {R T : List (Arc Nat)} (b : Board R T) :
    Board (R.map (arc n)) (T.map (arc n)) := by
  induction b with
  | fixed => exact .fixed
  | add _ ih => exact .add ih

theorem certify {A B L : List Nat} {R T : List (Arc Nat)}
    (sz : 3≤(A++B).length) (nd : (A++B).Nodup)
    (v : (A++B).all (valid hn r)) {m : Nat} (c : cover hn r (A++B) m)
    (board : Board R T) (l : (R.map Prod.fst).Perm (A++A))
    (j : (R.map Prod.snd).Perm (B++B)) (order : L.Perm (A++B))
    (g : grow T L) (e : T.all (edgeOK hn)) : BandCycle hn r := by
  have s := spans nd v c
  rw [List.map_append] at s
  refine X09_from_switches s (by simpa using sz) (mapped board) ⟨?_,?_⟩ ?_ ?_
  · simpa [List.map_map,Function.comp_def,arc] using l.map (bits n)
  · simpa [List.map_map,Function.comp_def,arc] using j.map (bits n)
  · rw [←List.map_append]
    intro p cl x mx y my
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp mx
    obtain ⟨w,b,rfl⟩ := List.mem_map.mp my
    exact growOk g (fun z => p (bits n z))
      (fun t m => cl (arc n t) (List.mem_map_of_mem m)) _ (order.symm.subset a) _ (order.symm.subset b)
  · intro f m
    obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,_,z⟩ := List.any_eq_true.mp (List.all_eq_true.mp e t k)
    refine ⟨0,i,?_⟩
    rw [rot_nil]
    exact (oneEdge n).2 (of_decide_eq_true (by simpa using z))
end Check
