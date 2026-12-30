import Gap

namespace Line.Gap
def fiber (L : List Entry) (z : W) : List Pair :=
    (L.filter (fun e => e.1 == z)).map Prod.snd

theorem fiber_mem (L : List Entry) (z : W) (x : Pair) : x ∈ fiber L z ↔ (z,x) ∈ L := by
  simp [fiber,List.mem_map]

theorem fiber_sum (D : List W) (L : List Entry) (nd : D.Nodup) :
    (D.map (fun z => (fiber L z).length)).sum ≤ L.length := by
  induction D generalizing L with
  | nil => simp
  | cons w D ih =>
    obtain ⟨h,d⟩ := List.nodup_cons.mp nd
    let f := fun e : Entry => !(e.1 == w)
    have eq : D.map (fun z => (fiber L z).length) =
        D.map (fun z => (fiber (L.filter f) z).length) := by
      apply List.map_congr_left
      intro z hz
      have nz : z ≠ w := by rintro rfl; contradiction
      simp only [fiber, List.length_map,List.filter_filter]
      have same : (fun a : Entry => a.1 == z && f a) = (fun a : Entry => a.1 == z) := by
        funext a
        by_cases e : a.1=z
        · simp [f,e,nz]
        · simp [e]
      rw [same]
    have len : (fiber L w).length + (L.filter f).length = L.length := by
      simp only [fiber,List.length_map]
      clear ih eq
      induction L with
      | nil => rfl
      | cons x L ih =>
        simp only [List.filter_cons,List.length_cons]
        by_cases e : x.1=w <;> simp [f,e] at * <;> omega
    simp only [List.map_cons,List.sum_cons]
    rw [eq]
    have := ih (L.filter f) d
    omega

theorem average (q r h T : Nat) (opt : Minimum q r h T) (D : List W)
    (L : List Entry) (nd : D.Nodup) (cov : ∀ z ∈ D, Cover q r h (fiber L z)) :
    D.length*T ≤ L.length := by
  apply Nat.le_trans _ (fiber_sum D L nd)
  clear nd
  induction D with
  | nil => simp
  | cons a D ih =>
    have b := opt.2 _ (cov a (by simp))
    have c := ih (fun z hz => cov z (.tail _ hz))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega

def boardCuts (m r h : Nat) (x : W) : List Entry :=
  (List.range (r+h)).map (cut (m+1) x)

def repairs (h : Nat) (D : List W) (v : W) : List Entry :=
  D.map (fun y => (0::v, [], y++Z (h-1))) ++
  D.map (fun y => (v++[0], Z (h-1)++y, []))

-- Only q^(m-1) blocks of length m start with zero, and for each such
-- block the same q^r choices repair *all* the left-protruding demands.
-- The right endpoint is treated symmetrically.
theorem lower (q r h m B E T : Nat) (hq : 2 ≤ q) (hh : 1 ≤ h)
    (opt : Minimum q r h T) (walk : Covers q (r+(m+1)) (r+(m+1)+h-1) B E) :
    q^(m+1)*T ≤ (E+1)*(r+h) + 2*q^m*q^r := by
  obtain ⟨y,p,t,ok,cov⟩ := walk
  obtain ⟨X,xlen,xmem⟩ := t.bag
  obtain ⟨D,_,dlen,dmem⟩ := (allWords q r (by omega)).2
  obtain ⟨V,_,vlen,vmem⟩ := (allWords q m (by omega)).2
  obtain ⟨A,nd,alen,amem⟩ := (allWords q (m+1) (by omega)).2
  let L := X.flatMap (boardCuts m r h) ++ V.flatMap (repairs h D)
  have len : L.length=(E+1)*(r+h) + 2*q^m*q^r := by
    unfold L
    rw [List.length_append, length_flat _ _ (r+h) (by simp [boardCuts]),
      length_flat _ _ (q^r+q^r) (by simp [repairs,dlen]),xlen,vlen]
    grind
  have Xlen (x : W) (hx : x ∈ X) : x.length = r+(m+1)+h-1 := by
    rw [t.info.2.2.2.1 x ((xmem x).mpr hx)]
    simp [Z]
  rw [←alen,←len]
  apply average _ _ _ _ opt A L nd
  intro z hz
  obtain ⟨zl,zv⟩ := (amem z).mp hz
  have z0 := valid_Z (q:=q) (by omega) (h-1)
  constructor
  · intro x hx
    rw [fiber_mem] at hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨w,hw,u⟩ := List.mem_flatMap.mp hx
      obtain ⟨j,jh,eq⟩ := List.mem_map.mp u
      have jlt := List.mem_range.mp jh
      have v := (ok w ((xmem _).mpr hw)).1
      have wl := Xlen w hw
      have e := (Prod.mk.inj eq).2
      rw [← e]
      exact ⟨by simp;omega,(parts v).1,(parts v).2⟩
    · obtain ⟨v,_,mem⟩ := List.mem_flatMap.mp hx
      rcases List.mem_append.mp mem with a|a
      · obtain ⟨w,hw,e⟩ := List.mem_map.mp a
        obtain ⟨l,v⟩ := (dmem w).mp hw
        rw [←(Prod.mk.inj e).2]
        exact ⟨by simp [Z,l];omega,valid_nil _,(valid_append _ _ _).mpr ⟨v,z0⟩⟩
      · obtain ⟨w,hw,e⟩ := List.mem_map.mp a
        obtain ⟨l,v⟩ := (dmem w).mp hw
        rw [←(Prod.mk.inj e).2]
        exact ⟨by simp [Z,l];omega,(valid_append _ _ _).mpr ⟨z0,v⟩,valid_nil _⟩
  · intro a b e
    obtain ⟨l,g⟩ := e
    simp only [List.length_append] at l
    obtain ⟨ga,gb⟩ := (valid_append _ _ _).mp g
    have d : b++a ∈ D := (dmem _).mpr ⟨by simp;omega,(valid_append _ _ _).mpr ⟨gb,ga⟩⟩
    obtain ⟨x,px,occ⟩ := cov (a++z++b) (by simp;omega) (by simp [ga,gb,zv])
    have hx := (xmem _).mp px
    rcases deletion a b z x m r h zl (Xlen x hx) occ with
      ⟨j,jh,ze,f⟩|⟨ha,v,vl,e⟩|⟨hb,v,vl,e⟩
    · refine ⟨_,(fiber_mem L z _).mpr ?_,f⟩
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,
        List.mem_map.mpr ⟨j,List.mem_range.mpr jh,Prod.ext ze rfl⟩⟩)
    · subst z
      have vv := ((valid_cons _ _ _).mp zv).2
      refine ⟨([], (b++a)++Z (h-1)),(fiber_mem L _ _).mpr ?_,
        ⟨a.length,[],by simpa using ha.symm⟩,⟨0,a++Z (h-1),by simp [Z]⟩⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,(vmem _).mpr ⟨vl,vv⟩,
        List.mem_append_left _ (List.mem_map.mpr ⟨b++a,d,rfl⟩)⟩)
    · subst z
      have vv := ((valid_append _ _ _).mp zv).1
      refine ⟨(Z (h-1)++(b++a),[]),(fiber_mem L _ _).mpr ?_,
        ⟨0,Z (h-1)++b,by simp [Z]⟩,⟨b.length,[],by simpa using hb.symm⟩⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,(vmem _).mpr ⟨vl,vv⟩,
        List.mem_append_right _ (List.mem_map.mpr ⟨b++a,d,rfl⟩)⟩)
end Line.Gap
#print axioms Line.Gap.minimum_exists
#print axioms Line.Gap.lower
#print axioms Line.Gap.insert
