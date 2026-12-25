import Cycle
import FinePivot
/-! F1-05. Kernel-checked cycle certificates in which no step deletes a one from a spaced word. -/
namespace FineCert
open DD Check Flux Chunk
variable {n : Nat}

/-- Two ones of `u` whose rotations differ: then `u` is not a spaced word. -/
def unspaced (n : Nat) (u : W) : Bool :=
  (List.range n).any fun i => u i && (List.range n).any fun j => u j && (List.range n).any fun k => u (i+k) != u (j+k)
def below (n : Nat) (u v : W) : Bool := (List.range n).all fun i => !u i || v i

theorem unspaced_ok {u : W} (h : unspaced n u = true) : ¬Spaced n u := by
  intro s
  simp only [unspaced,List.any_eq_true,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨i,_,a,j,_,b,k,_,c⟩ := h
  exact c (congrFun (s.1 i j a b) k)

theorem below_ok (hn : 0<n) {u v : W} (p : Per u n) (q : Per v n) (h : below n u v = true) :
    ∀ i, u i=true → v i=true := by
  intro i a
  simp only [below,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true'] at h
  have e : ∀ {x : W}, Per x n → x i = x (i%n) := by
    intro x r
    have := congrFun (r.extend (Nat.dvd_mul_right n (i/n))) (i%n)
    unfold R at this
    rwa [Nat.div_add_mod] at this
  have t := h _ (Nat.mod_lt i hn)
  rw [e p] at a;rw [e q]
  simpa [a] using t

def fineEdge (hn : 0<n) (e : Nat×Nat) : Bool :=
  (List.range n).any fun i =>
    let u := stream hn (bits n e.1);let v := stream hn (rot hn (bits n e.2) i)
    dist u v n == 1 && (unspaced n u || below n u v) && (unspaced n v || below n v u)

theorem fineEdge_ok {hn : 0<n} {a b : Nat} (h : fineEdge hn (a,b) = true) : FineAdj hn (bits n a) (bits n b) := by
  obtain ⟨i,_,z⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at z
  obtain ⟨⟨d,p⟩,q⟩ := z
  refine ⟨0,i,?_⟩
  rw [rot_nil]
  refine ⟨(oneEdge n).2 d,?_,?_⟩
  · intro s
    exact below_ok hn (periodic hn _) (periodic hn _) (p.resolve_left fun t => unspaced_ok t s)
  intro s
  exact below_ok hn (periodic hn _) (periodic hn _) (q.resolve_left fun t => unspaced_ok t s)

def stepAt (hn : 0<n) (S : List Nat) (i : Nat) : Bool := fineEdge hn (S.getD i 0, S.getD (i+1) 0)

/-- Distinctness with a bit mask of the entries already seen. -/
def fresh : Nat → List Nat → Bool
| _, [] => true
| m, x::l => !m.testBit x && fresh (m ||| 2^x) l

theorem fresh_ok : ∀ {l : List Nat} {m : Nat}, fresh m l = true → l.Nodup ∧ ∀ x∈l, m.testBit x = false
| [], _, _ => by simp
| x::l, m, h => by
    rw [fresh,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨a,b⟩ := fresh_ok h.2
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,decide_eq_false_iff_not] at b
    refine ⟨List.nodup_cons.mpr ⟨fun t => (b x t).2 rfl,a⟩,fun y t => ?_⟩
    rcases List.mem_cons.mp t with rfl|t
    · exact h.1
    exact (b y t).1

theorem mask_append (a b : List Nat) : mask (a++b) = mask a ||| mask b := by
  induction a with
  | nil => simp [mask]
  | cons x a ih => rw [List.cons_append,mask,mask,ih,Nat.or_assoc]
theorem maskOK_append {hn : 0<n} {S T : List Nat} {a b : Nat} (h : maskOK hn S a = true) (k : maskOK hn T b = true) :
    maskOK hn (S++T) (a|||b) = true := by
  simp only [maskOK,beq_iff_eq] at h k ⊢
  rw [List.flatMap_append,mask_append,h,k]

theorem cert {r m : Nat} {hn : 0<n} {S : List Nat} (sz : 3 ≤ S.length)
    (nd : fresh 0 S = true)
    (v : ∀ i, i < S.length → validAt hn r S i = true)
    (mk : maskOK hn S m = true) (cv : ∀ i, i < 2^n → coverAt n r m i = true)
    (adj : ∀ i, i < S.length - 1 → stepAt hn S i = true)
    (close : fineEdge hn (S.getD (S.length-1) 0, S.getD 0 0) = true) : Opus02.FineBand hn r := by
  have sp := spans (fresh_ok nd).1 (all_of v) (cover_of mk cv)
  obtain ⟨x,t,rfl⟩ : ∃ x t, S = x::t := by
    cases S with
    | nil => simp at sz
    | cons x t => exact ⟨x,t,rfl⟩
  have rt := CycleCert.routeIdx (E:=FineAdj hn) (bits n) x t (by
    intro i hi
    have w := adj i (by simp at hi ⊢; omega)
    have a := fineEdge_ok w
    rwa [getD_mem (by omega),getD_mem (by omega)] at a)
  refine ⟨(x::t).map (bits n),by simpa using sz,sp,bits n x,_,rt,?_⟩
  have c := fineEdge_ok close
  rw [getD_mem (by simp),getD_mem (by simp)] at c
  simpa [List.getLast_eq_getElem] using c
end FineCert
