import CellFree
set_option linter.unusedVariables false
/-! Transfer from stream tours to the integer necklace tours of Insertion.lean.
    Stream position j is bit q*(n-1-j) mod n. Rotation by d becomes rol by q*d. -/
namespace RowCell
open DD hiding rot Walk
open Gray06D Gray06E
open LocalCube (Trail head)
open scoped Classical
variable {n d q i j : Nat} {x y w : W} {L T : List W}

theorem pack (n : Nat) (f : Nat → Bool) : ∃ N, N<2^n ∧ ∀ b, b<n → N.testBit b=f b := by
  induction n with
  | zero => exact ⟨0,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨N,l,h⟩ := ih
    have top : N.testBit n=false := Nat.testBit_lt_two_pow l
    have pw : 2^n<2^(n+1) := by rw [Nat.pow_succ];have := Nat.pow_pos (a:=2) (n:=n) (by decide);omega
    cases e : f n with
    | false =>
      refine ⟨N,Nat.lt_trans l pw,fun b hb => ?_⟩
      by_cases c : b=n
      · rw [c,top,e]
      exact h b (by omega)
    | true =>
      refine ⟨N ||| 2^n,Nat.or_lt_two_pow (Nat.lt_trans l pw) pw,fun b hb => ?_⟩
      rw [Nat.testBit_or,Nat.testBit_two_pow]
      by_cases c : b=n
      · subst b;simp [top,e]
      simp [h b (by omega),Ne.symm c]

/-- N encodes x. -/
def Codes (n q : Nat) (x : W) (N : Nat) : Prop :=
  N<2^n ∧ ∀ i, i<n → N.testBit ((q*i)%n)=x (n-1-i)

theorem codes_exists (cp : q.Coprime n) (x : W) : ∃ N, Codes n q x N := by
  let inv : Nat → Nat := fun b => if h : ∃ i, i<n ∧ (q*i)%n=b then Classical.choose h else 0
  obtain ⟨N,l,h⟩ := pack n (fun b => x (n-1-inv b))
  refine ⟨N,l,fun i il => ?_⟩
  have e : ∃ k, k<n ∧ (q*k)%n=(q*i)%n := ⟨i,il,rfl⟩
  have v : inv ((q*i)%n)=i := by
    have s := Classical.choose_spec e
    simp only [inv,dif_pos e]
    exact mod_mul_inj cp s.1 il s.2
  rw [h _ (Nat.mod_lt _ (by omega)),v]

noncomputable def code (cp : q.Coprime n) (x : W) : Nat := Classical.choose (codes_exists cp x)
theorem code_spec (cp : q.Coprime n) (x : W) : Codes n q x (code cp x) :=
  Classical.choose_spec (codes_exists cp x)

theorem code_unique (cp : q.Coprime n) {N : Nat} (h : Codes n q x N) : N=code cp x := by
  have g := code_spec cp x
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases l : b<n
  · obtain ⟨i,il,rfl⟩ := mod_mul_surj cp l
    rw [h.2 i il,g.2 i il]
  have p : 2^n≤2^b := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.1 p),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g.1 p)]

theorem code_inj (n0 : 0<n) (cp : q.Coprime n) (px : Per x n) (py : Per y n)
    (e : code cp x=code cp y) : x=y := by
  have h : EqP x y n := by
    intro j jl
    have a := (code_spec cp x).2 (n-1-j) (by omega)
    have b := (code_spec cp y).2 (n-1-j) (by omega)
    rw [show n-1-(n-1-j)=j by omega] at a b
    rw [←a,←b,e]
  exact h.all px py n0

theorem code_rot (hn : 1<n) (cp : q.Coprime n) (px : Per x n) (d) :
    rot n (q*d) (code cp x)=code cp (R x d) := by
  have n0 : 0<n := by omega
  apply code_unique cp
  have g := code_spec cp x
  constructor
  · have h : code cp x<1<<<n := by rw [Nat.one_shiftLeft];exact g.1
    have h := (cyclic_ring hn).preserve (q*d) _ h
    rwa [show (ring n).width=n from rfl,Nat.one_shiftLeft] at h
  intro i il
  -- bit i comes from bit k with k+d ≡ i
  let k := (i+(n-d%n))%n
  have kl : k<n := Nat.mod_lt _ n0
  have dl := Nat.mod_lt d n0
  have ki : (k+d)%n=i := by
    unfold k
    rw [Nat.mod_add_mod,←Nat.add_mod_mod,show i+(n-d%n)+d%n=i+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt il]
  have e : dst n (q*d) ((q*k)%n)=(q*i)%n := by
    rw [dst,if_pos (Nat.mod_lt _ n0),Nat.mod_add_mod,←Nat.mul_add,←Nat.mul_mod_mod,ki]
  rw [←e,rot_bit n0,g.2 k kl]
  change _=x (d+(n-1-i))
  have t := Nat.mod_add_div (k+d) n
  rw [ki] at t
  rw [show d+(n-1-i)=(n-1-k)+n*((k+d)/n) by omega,←px.bit (_+_),Nat.add_mul_mod_self_left,px.bit]

theorem code_edge (cp : q.Coprime n) (e : Edge x y n) : oneFlip (code cp x) (code cp y)=true := by
  obtain ⟨j,jl,ne,eq⟩ := e
  have a := code_spec cp x
  have b := code_spec cp y
  apply flip_iff.mpr
  refine ⟨(q*(n-1-j))%n,?_⟩
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases l : t<n
  · obtain ⟨i,il,rfl⟩ := mod_mul_surj cp l
    rw [a.2 i il,b.2 i il]
    by_cases c : i=n-1-j
    · subst i
      rw [show n-1-(n-1-j)=j by omega]
      revert ne
      cases x j <;> cases y j <;> simp
    rw [eq _ (by omega) (by omega),Bool.xor_self]
    symm;apply decide_eq_false
    intro h
    exact c (mod_mul_inj cp (by omega) il h).symm
  have p : 2^n≤2^t := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.1 p),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.1 p)]
  symm;apply decide_eq_false
  intro h
  have := Nat.mod_lt (q*(n-1-j)) (by omega : 0<n)
  omega

theorem code_full (hn : 1<n) (cp : q.Coprime n) (f : Full n x) : FreeWord (ring n) (code cp x) := by
  have b : code cp x<1<<<(ring n).width := by
    rw [Nat.one_shiftLeft];exact (code_spec cp x).1
  refine ⟨b,((cyclic_ring hn).free_test b).mpr ?_⟩
  intro i il e
  obtain ⟨d,dl,rfl⟩ := mod_mul_surj cp il
  have r := (cyclic_ring hn).reduce (q*d) (code cp x)
  change rot n (q*d) _=rot n ((q*d)%n) _ at r
  rw [←r,code_rot hn cp f.1] at e
  have z := f.2 d dl (code_inj (by omega) cp (f.1.rot d) f.1 e)
  rw [z,Nat.mul_zero,Nat.zero_mod]

/-- Every rotation of a code is the code of a rotation. -/
theorem code_orbit (hn : 1<n) (cp : q.Coprime n) (px : Per x n) (i) :
    ∃ d, rot n i (code cp x)=code cp (R x d) := by
  obtain ⟨d,_,e⟩ := mod_mul_surj cp (Nat.mod_lt i (by omega : 0<n))
  refine ⟨d,?_⟩
  rw [←code_rot hn cp px]
  have a := (cyclic_ring hn).reduce (q*d) (code cp x)
  have b := (cyclic_ring hn).reduce i (code cp x)
  change _=rot n ((q*d)%n) _ at a
  change _=rot n (i%n) _ at b
  rw [a,b,e]

theorem code_onto (hn : 1<n) (cp : q.Coprime n) {N : Nat} (h : N<2^n) :
    ∃ x, Per x n ∧ code cp x=N := by
  refine ⟨fun j => N.testBit ((q*(n-1-j%n))%n),?_,?_⟩
  · funext j;simp [R,Nat.add_mod_left]
  symm
  apply code_unique cp
  refine ⟨h,fun i il => ?_⟩
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega : n-1-i<n),show n-1-(n-1-i)=i by omega]

theorem full_of_code (hn : 1<n) (cp : q.Coprime n) (px : Per x n)
    (f : FreeWord (ring n) (code cp x)) : Full n x := by
  refine ⟨px,fun d dl e => ?_⟩
  have h := code_rot hn cp px d
  rw [e] at h
  have r := (cyclic_ring hn).reduce (q*d) (code cp x)
  change _=rot n ((q*d)%n) _ at r
  rw [r] at h
  have z := ((cyclic_ring hn).free_test f.1).mp f.2 _ (Nat.mod_lt _ (by change 0<n;omega)) h
  exact mod_mul_inj cp dl (by omega) (by rw [Nat.mul_zero,Nat.zero_mod];exact z)

theorem trail_walk (cp : q.Coprime n) (t : Trail n x L y) {z : Nat}
    (last : oneFlip (code cp y) z=true) : Walk (L.map (code cp) ++ [z]) ∧
      ∃ K, L=x::K := by
  induction t with
  | single x => exact ⟨fun e he => by
      simp only [steps,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.tail_cons,
        List.zip_cons_cons,List.zip_nil_right,List.mem_singleton] at he
      rw [he];exact last,_,rfl⟩
  | step e _ ih =>
    obtain ⟨w,K,rfl⟩ := ih last
    refine ⟨?_,_,rfl⟩
    simp only [List.map_cons,List.cons_append] at w ⊢
    exact walk_cons.mpr ⟨code_edge cp e,w⟩

theorem tour_of_stream (hn : 1<n) (cp : q.Coprime n) (h : StreamTour n d) :
    PrimeTracks.Tour n ((q*d)%n) := by
  obtain ⟨x,y,T,t,close,full,nd,sep,cov⟩ := h
  have n0 : 0<n := by omega
  have A := cyclic_ring hn
  have ex : ∀ w, ∃ v : PrimeTracks.Point, w∈T → v.1∈representatives (ring n) (free (ring n)) ∧
      v.2<n ∧ rot n v.2 v.1=code cp w := by
    intro w
    by_cases hw : w∈T
    · obtain ⟨r,hr,j,jl,e⟩ := A.exists_rep (code_full hn cp (full w hw))
      refine ⟨(r,(n-j)%n),fun _ => ⟨hr,Nat.mod_lt _ n0,?_⟩⟩
      have u := A.undo jl (code cp w)
      have b := A.reduce (n-j) r
      change _=rot n ((n-j)%n) r at b
      rw [e] at u
      change rot n (n-j) r=_ at u
      rw [←b,u]
    exact ⟨(0,0),fun h => absurd h hw⟩
  let key : W → PrimeTracks.Point := fun w => Classical.choose (ex w)
  have ks : ∀ w∈T, (key w).1∈representatives (ring n) (free (ring n)) ∧
      (key w).2<n ∧ rot n (key w).2 (key w).1=code cp w := fun w => Classical.choose_spec (ex w)
  have wk : ∀ w∈T, PrimeTracks.word n (key w)=code cp w := by
    intro w hw
    obtain ⟨a,b,c⟩ := ks w hw
    rw [←c]
    exact A.agrees _ _ b (A.rep_iff.mp a).1.1
  have uniq : ∀ v∈T, ∀ w∈T, (key v).1=(key w).1 → v=w := by
    intro v hv w hw e
    obtain ⟨a,b,c⟩ := ks v hv
    obtain ⟨a',b',c'⟩ := ks w hw
    have u := A.undo b (key v).1
    change rot n (n-(key v).2) (rot n (key v).2 (key v).1)=_ at u
    rw [c] at u
    rw [←e,←u] at c'
    have m := A.mul (key w).2 (n-(key v).2) (code cp v)
    change rot n _ (rot n _ _)=_ at m
    rw [m] at c'
    obtain ⟨d,g⟩ := code_orbit hn cp (full v hv).1 ((key w).2+(n-(key v).2))
    rw [g] at c'
    exact sep v hv w hw d (code_inj n0 cp ((full v hv).1.rot d) (full w hw).1 c')
  let B := T.map key
  have kn : (B.map Prod.fst).Nodup := by
    simp only [B,List.map_map]
    exact List.pairwise_map.mpr (nd.imp_of_mem fun ha hb ne e => ne (uniq _ ha _ hb e))
  have rn : (representatives (ring n) (free (ring n))).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  have mem : ∀ r, r∈B.map Prod.fst ↔ r∈representatives (ring n) (free (ring n)) := by
    intro r
    simp only [B,List.map_map,List.mem_map,Function.comp_apply]
    constructor
    · rintro ⟨w,hw,rfl⟩;exact (ks w hw).1
    intro hr
    have fr := (A.rep_iff.mp hr).1
    have b := fr.1
    rw [show (ring n).width=n from rfl,Nat.one_shiftLeft] at b
    obtain ⟨w,pw,rfl⟩ := code_onto hn cp b
    obtain ⟨v,hv,i,e⟩ := cov w (full_of_code hn cp pw fr)
    refine ⟨v,hv,?_⟩
    obtain ⟨a,_,c⟩ := ks v hv
    have g := code_rot hn cp (full v hv).1 i
    rw [e,←c] at g
    have m := A.mul (q*i) (key v).2 (key v).1
    change rot n _ (rot n _ _)=_ at m
    rw [m] at g
    apply A.rep_eq (A.rep_iff.mp a).2 (A.rep_iff.mp hr).2 (i:=q*i+(key v).2) (j:=0)
    exact g.trans (A.id _).symm
  have close' : oneFlip (code cp y) (rot n (q*d) (code cp x))=true := by
    have px : Per x n := (full x (head t)).1
    rw [code_rot hn cp px]
    exact code_edge cp close
  obtain ⟨w,K,eK⟩ := trail_walk cp t close'
  refine ⟨B.map Prod.fst,List.perm_iff_count.mpr (fun r => by
    rw [kn.count,rn.count];simp only [mem r]),?_,B.map Prod.snd,by simp,?_,?_⟩
  · simp [B,eK]
  · intro s hs
    simp only [B,List.map_map,List.mem_map,Function.comp_apply] at hs
    obtain ⟨w,hw,rfl⟩ := hs
    exact (ks w hw).2.1
  have al : aligned (ring n) (B.map Prod.fst) (B.map Prod.snd)=T.map (code cp) := by
    rw [PrimeTracks.project]
    simp only [B,List.map_map]
    exact List.map_congr_left wk
  rw [closed,al]
  have hd : (T.map (code cp)).headD 0=code cp x := by rw [eK];rfl
  have fx := (code_full hn cp (full x (head t))).1
  change Walk (T.map (code cp) ++ [(ring n).rotate ((T.map (code cp)).headD 0) ((q*d)%n)])
  rw [hd,A.agrees _ _ (show (q*d)%n<(ring n).period from Nat.mod_lt _ n0) fx]
  have b := A.reduce (q*d) (code cp x)
  change rot n (q*d) _=rot n ((q*d)%n) _ at b
  rw [←b];exact w
end RowCell
