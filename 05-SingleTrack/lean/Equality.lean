import Results

namespace PrimeTracks
open Tracks Gray06D Gray06E Gray06F Multiplier
variable {p k n P s m : Nat}

/-- A word of the right width that never occurs. -/
def Missing (C : Code n P) (w : List Bool) :=
  w.length=n ∧ ∀ t, t<P → tab n (row C t) ≠ w

def SameGroup (C : Code n P) (s i j : Nat) := C.a i % s = C.a j % s

def GroupConstant (C : Code n P) (s : Nat) (w : List Bool) :=
  ∀ i j, i<n → j<n → SameGroup C s i j → bits w i=bits w j

theorem distinct (C : Code n P) {i j : Nat} (hi : i<n) (hj : j<n)
    (e : C.a i%P=C.a j%P) : i=j := by
  apply projectedInjective C hi hj
  intro t
  have u (v) : C.f (v+C.a i)=C.f (v+C.a j) := same_phase C (by
    rw [←Nat.add_mod_mod,e,Nat.add_mod_mod])
  rw [←shiftedChange,←shiftedChange]
  simp only [change,u]

theorem groups (C : Code n P) (ps : p*s=P) (r : Nat → Nat)
    (lt : ∀ i, i<n → r i<m) (eq : ∀ i j, i<n → j<n → (r i=r j ↔ SameGroup C s i j)) :
    n ≤ m*p := by
  let f := fun i => (r i,C.a i%P/s)
  let L := (List.range m).flatMap fun j => (List.range p).map fun u => (j,u)
  have hS := Nat.pos_of_mul_pos_left (ps.symm ▸ C.pos : 0<p*s)
  have nd : ((List.range n).map f).Nodup := by
    apply map_nodup List.nodup_range
    intro i a j b h
    have hi := List.mem_range.mp a
    have hj := List.mem_range.mp b
    obtain ⟨u,v⟩ := Prod.mk.inj h
    have t := (eq i j hi hj).mp u
    unfold SameGroup at t
    apply distinct C hi hj
    have sv : s ∣ P := ⟨p,ps.symm.trans (Nat.mul_comm p s)⟩
    have x := Nat.mod_add_div (C.a i%P) s
    have y := Nat.mod_add_div (C.a j%P) s
    rw [Nat.mod_mod_of_dvd _ sv,t,v] at x
    rw [Nat.mod_mod_of_dvd _ sv] at y
    exact x.symm.trans y
  have sub : ∀ a, a ∈ (List.range n).map f → a ∈ L := by
    intro a h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    refine List.mem_flatMap.mpr ⟨r i,List.mem_range.mpr (lt i (List.mem_range.mp hi)),
      List.mem_map.mpr ⟨C.a i%P/s,List.mem_range.mpr ?_,rfl⟩⟩
    rw [Nat.div_lt_iff_lt_mul hS,ps]
    exact Nat.mod_lt _ C.pos
  simpa [L,List.length_flatMap,List.map_const',List.sum_replicate_nat] using count_subset nd sub

theorem rigid (C : Code (p^k*p) P) (hp : PrimeDiv p) (po : p%2=1) (ke : 1≤k)
    (maximal : P+2^(p^k)=2^(p^k*p)) :
    let s := P/p
    (∀ i, i<p^k*p → ∃ j, j<p^k*p ∧ (s+C.a i)%P=C.a j%P) ∧
    (∃ r, Onto (p^k*p) (p^k) r ∧ (∀ i, i<p^k*p → r i<p^k) ∧
      ∀ i j, i<p^k*p → j<p^k*p → (r i=r j ↔ SameGroup C s i j)) ∧
    (∀ w, Missing C w ↔ w.length=p^k*p ∧ GroupConstant C s w) ∧
    (∀ i j, i<p^k*p → j<p^k*p →
      (SameGroup C s i j ↔ ∀ w, Missing C w → bits w i=bits w j)) := by
  intro s
  let n := p^k*p
  have pos := hp.1
  have pp : 0<p := by omega
  have lo : 2≤p^k := by
    have e := Nat.pow_le_pow_right pp ke
    rw [Nat.pow_one] at e;omega
  have hi : p^k≤n := Nat.le_mul_of_pos_right _ pp
  have odd : n%2=1 := by
    unfold n
    have e (m) : p^m%2=1 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.pow_succ,Nat.mul_mod,po,ih]
    rw [Nat.mul_mod,po,e]
  have four : 4 ∣ P := by
    have a : 4 ∣ 2^(p^k) := Nat.pow_dvd_pow 2 lo
    have b : 4 ∣ 2^(p^k*p) := Nat.pow_dvd_pow 2 (Nat.le_trans lo hi)
    exact (Nat.dvd_add_iff_left a).mpr (maximal.symm ▸ b)
  have div : p ∣ P := Nat.dvd_trans (Nat.dvd_mul_left p (p^k))
    (Nat.dvd_trans (Nat.dvd_mul_left _ 2) (periodDiv C))
  have ps : p*s=P := Nat.mul_div_cancel' div
  have hS := Nat.pos_of_mul_pos_left (ps.symm ▸ C.pos : 0<p*s)
  have hL := Nat.mul_lt_mul_of_pos_right pos hS
  rw [Nat.one_mul,ps] at hL
  have a : ∀ i, i<n → ∃ j, j<n ∧ (s+C.a i)%P=C.a j%P := by
    intro i li
    obtain ⟨j,lj,h⟩ := translated hp C.pos (b:=change C.f) (a:=C.a)
      (by intro t; unfold change; rw [show t+P+1=t+1+P by omega,C.per,C.per])
      (fun t => by simpa only [shiftedChange] using C.one t) ps li
    obtain ⟨z,hz⟩ := (offset_iff C.f _ _).mp h
    exact ⟨j,lj,(rigid_point C odd four hz).1⟩
  let π := fun i => if l : i<n then Classical.choose (a i l) else 0
  have E (i) (l : i<n) : π i<n ∧ (s+C.a i)%P=C.a (π i)%P := by
    simp only [π,dif_pos l];exact Classical.choose_spec (a i l)
  obtain ⟨m,r,onR,lt,eq⟩ := compress (fun i => C.a i%s) n
  have h : Signed C s π (fun _ => false) :=
    (oddSigned_iff C odd four _ _ _).mpr (fun i li => ⟨(E i li).2,rfl⟩)
  have stable (i) (l : i<n) : r (π i)=r i := by
    apply (eq _ _ (E i l).1 l).mpr
    have e := congrArg (fun x => x%s) (E i l).2
    have dv : s ∣ P := ⟨p,ps.symm.trans (Nat.mul_comm p s)⟩
    simp only [Nat.mod_mod_of_dvd _ dv,Nat.add_mod_left] at e
    exact e.symm
  let B : Block C m := ⟨s,π,r,fun _ => false,fun _ => false,h,
    fun u => Nat.not_le.mpr hL (Nat.le_of_dvd hS u),
    fun i l => (E i l).1,onR,stable,fun _ _ => rfl⟩
  have bound := blockBound B.shift B.proper B.closed B.surj B.stable B.sign
  have e : m=p^k := by
    have low := Nat.le_of_mul_le_mul_right (groups C ps r lt eq) pp
    by_cases l : p^k<m
    · have := Nat.pow_lt_pow_right (by decide : 1<2) l
      omega
    omega
  subst m
  refine ⟨a,⟨r,onR,lt,eq⟩,?_⟩
  have classification (w) : Missing C w ↔ w.length=n ∧ GroupConstant C s w := by
    constructor
    · rintro ⟨width,miss⟩
      refine ⟨width,?_⟩
      have u := (equality_omits B maximal w width).mp miss
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp u
      intro i j il jl same
      simp only [B,copy,bits_tab il,bits_tab jl,(eq i j il jl).mpr same]
    rintro ⟨width,gc⟩
    refine ⟨width,(equality_omits B maximal w width).mpr ?_⟩
    let rep := fun j => if l : j<p^k then Classical.choose (onR j l) else 0
    have re (j) (l : j<p^k) : rep j<n ∧ r (rep j)=j := by
      simp only [rep,dif_pos l];exact Classical.choose_spec (onR j l)
    let v := tab (p^k) (fun j => bits w (rep j))
    refine List.mem_map.mpr ⟨v,cube_mem.mpr (by simp [v,tab]),?_⟩
    apply word_eq (by simp [B,copy,tab,width,n])
    intro i il
    have ln : i<n := by simpa [B,copy,tab] using il
    have u := re (r i) (lt i ln)
    change i<p^k*p at ln
    simp only [B,copy,bits_tab ln,Bool.xor_false,v,bits_tab (lt i ln)]
    exact gc _ _ u.1 ln ((eq _ _ u.1 ln).mp u.2)
  refine ⟨classification,?_⟩
  intro i j il jl
  constructor
  · intro same w miss
    exact ((classification w).mp miss).2 i j il jl same
  intro h
  let w := tab (p^k*p) (fun l => decide (r i=r l))
  have m : Missing C w := by
    apply (classification _).mpr
    refine ⟨by simp [w,tab,n],?_⟩
    intro x y xl yl same
    simp only [w,bits_tab xl,bits_tab yl,(eq x y xl yl).mpr same]
  have u := h w m
  simp only [w,bits_tab il,bits_tab jl,eq_self,decide_true,true_eq_decide_iff] at u
  exact (eq _ _ il jl).mp u

end PrimeTracks
#print axioms PrimeTracks.rigid
#print axioms Gray06D.q9_correct
#print axioms Gray06F.exactNine
