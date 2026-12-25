import Interface
/-! Necessity of the parity condition for paths in simultaneous cyclic quotients.
Complementing one whole position orbit swaps the two colours. -/
namespace W1
open Classical
noncomputable section
variable {n q : Nat} {x y : W n} {A : Fin n → Prop}
variable (G : Wheel n)

theorem Wheel.weight (r : G.R x y) : wt x=wt y := by
  obtain ⟨b,e⟩ := r
  let L := List.finRange n
  have d : (L.map (G.p b)).Nodup := List.pairwise_map.mpr ((nd n).imp (fun e g => e (G.inj b g)))
  have perm : (L.map (G.p b)).Perm L := by
    refine permND d (nd n) ?_
    intro j
    exact ⟨fun _ => List.mem_finRange _,fun _ => List.mem_map.mpr
      ⟨G.p (G.h-b%G.h) j,List.mem_finRange _,by rw [←G.add,Nat.add_comm,G.add,G.cancel]⟩⟩
  have s : ∀ u v : List (Fin n), u.Perm v → (u.map y).sum=(v.map y).sum := by
    intro u v t
    induction t with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ i j => exact i.trans j
  rw [funext e]
  simpa [L,wt,Function.comp_def] using s _ _ perm

theorem roadEnds {l} (r : Road Step x y l) :
    2*T l signed=signed x+signed y := by
  induction r with
  | one => simp;omega
  | cons e _ ih => rw [T_cons];have := signedEdge e; omega

theorem Wheel.necessary (o : q%2=1) (a : G.Stable A) (i) (v : A i)
    (p : Tour (Valid A q) G.R Step x y) : wt x%2≠wt y%2 := by
  obtain ⟨l,r,g,d,c⟩ := p
  let B := G.Orb i
  let flip := fun (w : W n) j => if B j then q-w j else w j
  have ok : ∀ w, Valid A q w → Valid A q (flip w) := by
    intro w vw j
    by_cases k : B j
    · simp only [flip,if_pos k]
      obtain ⟨b,rfl⟩ := k
      exact ⟨by omega,fun _ => (a _ _).mpr v⟩
    simp only [flip,if_neg k];exact vw j
  have op : ∀ w, Valid A q w → signed (flip w)= -signed w := by
    intro w vw
    let rest := cut (fun j => ¬B j) w
    have f : plus (flip w) w=plus (mark B q) (plus rest rest) := by
      funext j
      by_cases k : B j
      · simp [flip,rest,plus,mark,cut,k,Nat.sub_add_cancel (vw j).1]
      simp [flip,rest,plus,mark,cut,k]
    have t := congrArg wt f
    rw [wPlus,wPlus,wPlus,wtMark,G.sz i] at t
    have h : G.h*q%2=1 := by rw [Nat.mul_mod,o,G.odd]
    unfold signed sign; split <;> split <;> omega
  have sym : ∀ w z, Valid A q w → G.R (flip w) z → G.R (flip z) w := by
    intro w z vw e
    obtain ⟨b,f⟩ := G.sym e
    refine ⟨b,?_⟩
    intro j
    have u := f j
    by_cases g : B j
    · have k := (G.stable i b j).mpr g
      simp only [flip,B,if_pos k] at u
      simp only [flip,if_pos g]
      have wv := (vw (G.p b j)).1
      omega
    have k : ¬B (G.p b j) := fun h => g ((G.stable i b j).mp h)
    simp only [flip,if_neg k] at u
    simp only [flip,if_neg g,u]
  have unique : ∀ u∈l, ∀ w∈l, G.R u w → u=w := by
    clear r g c
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨h,t⟩ := List.pairwise_cons.mp d
      intro u m w b e
      rcases List.mem_cons.mp m with rfl|m' <;> rcases List.mem_cons.mp b with rfl|b'
      · rfl
      · exact (h _ b' e).elim
      · exact (h _ m' (G.sym e)).elim
      exact ih t _ m' _ b' e
  have dd : l.Nodup := d.imp (fun h e => h (by rw [e]; exact G.rflR _))
  let F := fun u w => if G.R (flip u) w then signed u else 0
  have row : ∀ u∈l, T l (F u)=signed u := by
    intro u m
    obtain ⟨z,v,t⟩ := c _ (ok u (g _ m))
    rw [T_solo dd v]
    · simp [F,t]
    intro w b ne
    exact if_neg (fun e => ne (unique _ b _ v (G.trans (G.sym e) t)))
  have col : ∀ u∈l, T l (fun w => F w u)= -1*signed u := by
    intro u m
    obtain ⟨z,v,t⟩ := c _ (ok u (g _ m))
    rw [T_solo dd v]
    · have t' := sym u z (g _ m) t
      have h : signed z=signed (flip u) := congrArg sign (G.weight t).symm
      simp [F,t',h,op u (g _ m)]
    intro w b ne
    exact if_neg (fun e => ne (unique _ b _ v (G.trans (G.sym (sym w u (g _ b) e)) t)))
  have eq := T_swap l l F
  rw [T_congr row,T_congr col,T_mul] at eq
  have := roadEnds r
  have E : T l signed=0 := by omega
  rw [E] at this
  unfold signed sign at this
  intro same
  rw [same] at this
  split at this <;> omega

theorem corner_iff (o : q%2=1) (a : G.Stable A) (i) (v : A i)
    (s : G.Corner A q x) (t : G.Corner A q y) :
    Tour (Valid A q) G.R Step x y ↔ wt x%2≠wt y%2 :=
  ⟨G.necessary o a i v,G.corners (alphabets q (by omega)) o a s t⟩
end
end W1
