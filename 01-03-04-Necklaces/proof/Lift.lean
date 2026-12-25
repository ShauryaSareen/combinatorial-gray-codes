import Surgery
namespace DD
variable {n : Nat} {hn : 0<n} {a b c : Word n}

theorem undoStream (x y : Word n) (e : stream hn x = stream hn y) : x=y := by
  simpa only [readback] using congrArg (takeBits n) e

theorem rot_add (i j : Nat) : rot hn (rot hn a i) j = rot hn a (i+j) := by
  apply undoStream (hn:=hn)
  rw [stream_rot,stream_rot,stream_rot,rr]

theorem rot_red (i : Nat) : rot hn a (i%n) = rot hn a i := by
  apply undoStream (hn:=hn)
  rw [stream_rot,stream_rot,(periodic hn a).red]

theorem rot_nil : rot hn a 0 = a := by
  apply undoStream (hn:=hn)
  rw [stream_rot,r0]

theorem rotate_one {x y : W} (p : Per x n) (q : Per y n) (z : Edge x y n) (i : Nat) :
    Edge (R x i) (R y i) n := by
  obtain ⟨k,l,h,t⟩ := z
  have hn : 0<n := by omega
  let j := (k+(n-i%n))%n
  have d : (i+j)%n=k := by
    unfold j
    rw [Nat.add_mod_mod,←Nat.mod_add_mod]
    have := Nat.mod_lt i hn
    rw [show i%n+(k+(n-i%n))=n+k by omega,Nat.add_mod_left,Nat.mod_eq_of_lt l]
  refine ⟨j,Nat.mod_lt _ hn,?_,?_⟩
  · rw [R,R,←p.bit (i+j),←q.bit (i+j),d];exact h
  intro u v w
  rw [R,R,←p.bit (i+u),←q.bit (i+u)]
  apply t _ (Nat.mod_lt _ hn)
  intro g
  have e := congrArg (fun z => (z+(n-i%n))%n) g
  change ((i+u)%n+(n-i%n))%n = j at e
  rw [Nat.mod_add_mod,Nat.add_assoc,←Nat.mod_add_mod] at e
  have := Nat.mod_lt i hn
  rw [show i%n+(u+(n-i%n))=n+u by omega,Nat.add_mod_left,Nat.mod_eq_of_lt v] at e
  exact w e

def OrbAdj (hn : 0<n) (a b : Word n) :=
  ∃ i j, Edge (stream hn (rot hn a i)) (stream hn (rot hn b j)) n

theorem align (e : OrbAdj hn a b) (k : Nat) :
    ∃ t, hamming hn (rot hn a k) (rot hn b t)=1 := by
  obtain ⟨i,j,f⟩ := e
  let r := n-i%n+k
  have h := rotate_one (periodic hn _) (periodic hn _) f r
  rw [←stream_rot,←stream_rot,rot_add,rot_add] at h
  have eq : rot hn a (i+r) = rot hn a k := by
    rw [←rot_red (i+r),←Nat.mod_add_mod]
    have := Nat.mod_lt i hn
    rw [show i%n+r=n+k by unfold r;omega,Nat.add_mod_left,rot_red]
  rw [eq] at h
  exact ⟨_,h.one⟩

noncomputable def rep (hn : 0<n) (a : Word n) : W :=
  R (stream hn a) (Classical.choose (leastRot (periodic hn a) hn))

theorem rep_spec (hn : 0<n) (a : Word n) :
    ∃ i, i<n ∧ rep hn a = R (stream hn a) i ∧ Small (rep hn a) := by
  obtain ⟨d,t⟩ := Classical.choose_spec (leastRot (periodic hn a) hn)
  exact ⟨_,d,rfl,t⟩

theorem rep_eq (hn : 0<n) (a : Word n) (k : Nat) (s : Small (R (stream hn a) k)) :
    rep hn a = R (stream hn a) k := by
  obtain ⟨i,d,e,t⟩ := rep_spec hn a
  rw [e] at t ⊢
  rw [←(periodic hn a).red k] at s ⊢
  have u := Nat.mod_lt k hn
  have m := s (n-k%n+i)
  have l := t (n-i+k%n)
  rw [rr,show k%n+(n-k%n+i)=n+i by omega,(periodic hn a).add] at m
  rw [rr,show i+(n-i+k%n)=n+k%n by omega,(periodic hn a).add] at l
  exact l.antisym m

theorem rep_rot (k : Nat) : rep hn (rot hn a k) = rep hn a := by
  obtain ⟨i,_,e,t⟩ := rep_spec hn (rot hn a k)
  rw [e,stream_rot,rr] at t ⊢
  exact (rep_eq hn a _ t).symm

theorem rep_rel (e : rep hn a = rep hn b) : ∃ k, k<n ∧ rot hn a k=b := by
  obtain ⟨i,_,u,_⟩ := rep_spec hn a
  obtain ⟨j,d,v,_⟩ := rep_spec hn b
  rw [u,v] at e
  refine ⟨(i+(n-j))%n,Nat.mod_lt _ hn,?_⟩
  rw [rot_red]
  apply undoStream (hn:=hn)
  rw [stream_rot,←rr,e,rr,Nat.add_sub_of_le (by omega)]
  exact periodic hn b

theorem lift_walk {l : List (Word n)} (h : Walk (OrbAdj hn) (a::l)) (k : Nat) :
    ∃ m, (rot hn a k :: m).map (rep hn) = (a::l).map (rep hn) ∧
      Walk (fun x y => hamming hn x y=1) (rot hn a k :: m) := by
  induction l generalizing a k with
  | nil =>
    refine ⟨[],by simp [rep_rot],?_⟩
    intro x y u v r
    have := congrArg List.length r;simp at this;omega
  | cons b l ih =>
    obtain ⟨j,g⟩ := align (h a b [] l rfl) k
    obtain ⟨m,t,w⟩ := ih (a:=b) (fun x y u v z => h x y (a::u) v (by simp [z])) j
    refine ⟨rot hn b j :: m,?_,?_⟩
    · rw [List.map_cons,List.map_cons (a:=a),rep_rot,t]
    intro x y u v e
    cases u with
    | nil =>
      simp at e
      rw [←e.1,←e.2.1]
      exact g
    | cons d u => exact w x y u v (List.cons.inj e).2

/-- Once a spanning quotient walk is supplied, no compatibility assumption
between independently chosen lifts of neighbouring edges is needed. -/
theorem lift_code (hn : 0<n) (l : List (Word n)) (h : Walk (OrbAdj hn) l)
    (nd : (l.map (rep hn)).Nodup) (cov : ∀ a, rep hn a ∈ l.map (rep hn)) :
    ∃ m, Code hn m := by
  cases l with
  | nil => have := cov (fun _ => false);simp at this
  | cons a l =>
    obtain ⟨m,t,w⟩ := lift_walk h 0
    let q := rot hn a 0 :: m
    have z : (q.map (rep hn)).Nodup := t.symm ▸ nd
    have aux : ∀ L : List (Word n), (L.map (rep hn)).Nodup → L.Nodup ∧
        ∀ b, b ∈ L → ∀ c, c ∈ L → rep hn b=rep hn c → b=c := by
      intro L
      induction L with
      | nil => simp
      | cons x L ih =>
        rw [List.map_cons,List.nodup_cons]
        rintro ⟨f,d⟩
        obtain ⟨g,i⟩ := ih d
        refine ⟨List.nodup_cons.mpr ⟨fun u => f (List.mem_map.mpr ⟨_,u,rfl⟩),g⟩,?_⟩
        intro b u c v e
        rcases List.mem_cons.mp u with rfl|u1 <;> rcases List.mem_cons.mp v with rfl|v1
        · rfl
        · exact False.elim (f (List.mem_map.mpr ⟨_,v1,e.symm⟩))
        · exact False.elim (f (List.mem_map.mpr ⟨_,u1,e⟩))
        · exact i _ u1 _ v1 e
    obtain ⟨d,u⟩ := aux q z
    refine ⟨q,d,?_,w⟩
    intro x
    have c : rep hn x ∈ q.map (rep hn) := by rw [show q.map _ = _ from t];exact cov x
    obtain ⟨y,v,e⟩ := List.mem_map.mp c
    refine ⟨y,v,rep_rel e.symm,?_⟩
    rintro _ b j _ rfl
    exact u _ b _ v ((rep_rot _).trans e.symm)
end DD
