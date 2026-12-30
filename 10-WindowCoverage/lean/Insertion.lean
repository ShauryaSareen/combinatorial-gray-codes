import Deletion
import Batches
namespace Line.Gap
variable {q h B r s t n : Nat}

def block (x : Pair) (u : W) (s r q : Nat) : Pred :=
  fun w => ∃ a b v, words q r (a++b) ∧ fits x a b ∧ words q s v ∧ w=a++u++v++b

theorem grayBlock (hq : 2 ≤ q) (hh : 1 ≤ h) (x : Pair) (hx : choice q r h x)
    (u : W) (hu : words q t u) (safe : wt u + r+(h-1)+s ≤ B) :
    Batch q (r+t+s+h-1) B (q^s+2*(r+t+s+h-1)) (block x u s r q) := by
  obtain ⟨l,v0,v1⟩ := hx
  obtain ⟨ul,uv⟩ := hu
  obtain ⟨y,g⟩ := (allWords q s (by omega)).1
  have walk := (g.prefix (x.1++u)).suffix x.2
  have ok : ∀ z, (∃ v, (∃ w, words q s w ∧ v=x.1++u++w) ∧ z=v++x.2) → Legal q B z := by
    rintro z ⟨_,⟨w,⟨wl,wv⟩,rfl⟩,rfl⟩
    refine ⟨by simp [v0,v1,uv,wv],?_⟩
    have f (a : W) : wt a ≤ a.length := List.countP_le_length
    have := f w
    have := f x.1
    have := f x.2
    simp only [wt_add]
    omega
  apply (Batch.scan (width:=r+t+s+h-1) (B:=B) (by omega) walk
    (by simp [Z];omega) ok).weaken (Nat.le_refl _)
  rintro w ⟨a,b,v,e,f,g,rfl⟩
  have len := e.1
  simp at len
  refine ⟨_,⟨_,⟨v,g,rfl⟩,rfl⟩,?_⟩
  simpa using insert f (u++v) (by omega)

theorem loopList {α : Type} (hq : 2 ≤ q) (D : List α) (cost : Nat)
    (P : α → Pred) (e : ∀ a ∈ D, Batch q n B cost (P a)) :
    Batch q n B (D.length*cost) (fun w => ∃ a ∈ D, P a w) := by
  have eq : (D.map (fun _ => cost)).sum = D.length*cost := by
    clear e
    induction D with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [←eq]
  exact Batch.each (by omega) D P _ e

def location (q r s : Nat) (u : W) : Pred :=
  fun w => ∃ a b v, words q r (a++b) ∧ words q s v ∧ w=a++u++v++b

theorem goodPrefix (hq : 2 ≤ q) (hh : 1 ≤ h) (L : List Pair) (cov : Cover q r h L)
    (u : W) (hu : words q t u) (safe : wt u + r+(h-1)+s ≤ B) :
    Batch q (r+t+s+h-1) B (L.length*(q^s+2*(r+t+s+h-1))) (location q r s u) := by
  have b := loopList hq L (q^s+2*(r+t+s+h-1)) (fun x => block x u s r q)
    (fun x mem => grayBlock hq hh x (cov.1 x mem) u hu safe)
  apply b.weaken (Nat.le_refl _)
  rintro w ⟨a,b,v,h,g,rfl⟩
  obtain ⟨x,m,f⟩ := cov.2 a b h
  exact ⟨x,m,a,b,v,h,f,g,rfl⟩

-- If a prefix is too heavy, use one full window instead of all h.
theorem anyPrefix (hq : 2 ≤ q) (hh : 1 ≤ h) (hb : r+t+s ≤ B)
    (u : W) (hu : words q t u) :
    Batch q (r+t+s+h-1) B ((r+1)*q^r*(q^s+2*(r+t+s+h-1))) (location q r s u) := by
  obtain ⟨D,_,de,dm⟩ := (allWords q r (by omega)).2
  let L := (List.range (r+1)).flatMap (fun i => D.map (fun w => (w.take i,w.drop i)))
  have le : L.length=(r+1)*q^r := by
    unfold L
    rw [length_flat _ _ (q^r) (by simp [de]),List.length_range]
  let P := fun x : Pair => fun w => ∃ v, words q s v ∧ w=x.1++u++v++x.2
  have b (x : Pair) (mem : x ∈ L) :
      Batch q (r+t+s+h-1) B (q^s+2*(r+t+s+h-1)) (P x) := by
    obtain ⟨i,_,e⟩ := List.mem_flatMap.mp mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp e
    obtain ⟨wl,wv⟩ := (dm w).mp hw
    obtain ⟨ul,uv⟩ := hu
    obtain ⟨y,g⟩ := (allWords q s (by omega)).1
    have walk := (g.prefix (w.take i++u)).suffix (w.drop i++Z (h-1))
    apply (Batch.scan (width:=r+t+s+h-1) (B:=B) (q:=q) (by omega) walk
      (by simp [Z];omega) ?_).weaken (Nat.le_refl _)
    · rintro w' ⟨v,vh,rfl⟩
      exact ⟨_,⟨_,⟨v,vh,rfl⟩,rfl⟩,.inl ⟨0,0,Z (h-1),by simp [Z]⟩⟩
    · rintro z ⟨_,⟨v,⟨vl,vv⟩,rfl⟩,rfl⟩
      have z0 := valid_Z (q:=q) (by omega) (h-1)
      refine ⟨by simp [uv,vv,(parts (i:=i) wv).1,(parts (i:=i) wv).2,z0],?_⟩
      rw [←List.append_assoc,wt_add,show wt (Z (h-1))=0 by simp [wt,Z,List.countP_replicate],
        Nat.add_zero]
      exact Nat.le_trans List.countP_le_length (by simp;omega)
  rw [←le]
  apply (loopList hq L _ P b).weaken (Nat.le_refl _)
  rintro w ⟨a,b,v,e,f,rfl⟩
  have len := e.1
  simp at len
  refine ⟨(a,b),?_,v,f,rfl⟩
  exact List.mem_flatMap.mpr ⟨a.length,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨a++b,(dm _).mpr e,by simp⟩⟩

/-- Every word of length r+t has some length-t factor in U. -/
def Hits (q r t : Nat) (U : List W) :=
  ∀ y, words q (r+t) y → ∃ a u b, u ∈ U ∧ y=a++u++b

theorem hit_long {U : List W} (hit : Hits q r t U) (validU : ∀ u ∈ U, words q t u)
    (w : W) (hw : words q (r+t+s) w) : ∃ u ∈ U, location q r s u w := by
  obtain ⟨l,g⟩ := hw
  obtain ⟨a,u,b,h,e⟩ := hit (w.take (r+t)) ⟨by simp;omega,(parts g).1⟩
  have eq : w = a++u++(b++w.drop (r+t)) := by rw [← List.append_assoc,←e,List.take_append_drop]
  let y := b++w.drop (r+t)
  have ul := (validU u h).1
  have le := congrArg List.length e
  simp only [List.length_take,List.length_append] at le
  have sy : s ≤ y.length := by simp [y];omega
  have gv : valid q (a++u++y) := by rw [←eq];exact g
  simp only [valid_append] at gv
  refine ⟨u,h,a,y.drop s,y.take s,⟨?_,(valid_append _ _ _).mpr ⟨gv.1.1,(parts gv.2).2⟩⟩,
    ⟨by simp [sy],(parts gv.2).1⟩,?_⟩
  · simp [y];omega
  · rw [List.append_assoc (a++u),List.take_append_drop]
    exact eq

/-- Finite upper bound. U contains the safe prefixes, V the remaining ones.
No asymptotic assumption, no free resets, and no heavy intermediate boards. -/
theorem upper (q r h t s B T : Nat) (hq : 2 ≤ q) (hh : 1 ≤ h) (hb : r+t+s ≤ B)
    (opt : Minimum q r h T) (U V : List W)
    (val : ∀ u ∈ U++V, words q t u)
    (safe : ∀ u ∈ U, wt u+r+(h-1)+s ≤ B) (hit : Hits q r t (U++V)) :
    ∃ E, Covers q (r+t+s) (r+t+s+h-1) B E ∧
    E ≤ (U.length*T + V.length*((r+1)*q^r)) * (q^s+2*(r+t+s+h-1)) := by
  obtain ⟨L,c,e⟩ := opt.1
  have a := loopList hq U _ (location q r s)
    (fun u h => goodPrefix hq hh L c u (val u (List.mem_append_left _ h)) (safe u h))
  have b := loopList hq V _ (location q r s)
    (fun u h => anyPrefix hq hh hb u (val u (List.mem_append_right _ h)))
  rw [e] at a
  apply Batch.obtainWalk
  apply (a.join b).weaken (by grind)
  intro w hw
  obtain ⟨u,mem,p⟩ := hit_long hit val w hw
  rcases List.mem_append.mp mem with g|g
  · exact .inl ⟨u,g,p⟩
  · exact .inr ⟨u,g,p⟩
end Line.Gap
#print axioms Line.Gap.upper
