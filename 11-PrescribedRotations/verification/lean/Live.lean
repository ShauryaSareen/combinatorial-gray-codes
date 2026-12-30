import Slices
namespace DD.Blocks
variable {n : Nat} {x y z : W} {J K : Job n}

structure Live (J : Job n) where
  q : List (Job n)
  a : Word n
  b : Word n
  l : List (Word n)
  orig : List (Word n)
  sort : Sorted (J::q)
  unique : Unique (J::q)
  ordered : Ordered J.jump.pos orig
  perm : l.Perm orig
  pr : Preserves (keep (J::q)) orig l
  walk : Route (Allow J.jump.pos (J::q)) a l b

theorem Marked.head (g : Marked J x) : x 0=true :=
  lead1 (J.jump.by'.head J.nz) (J.D.zoneLo J.size g.2.1)

theorem Marked.mem {l} (g : Marked J x) (o : Ordered J.jump.pos l) : tag n x ∈ l := by
  apply (o.1 _).mpr
  rw [tagStream _ g.2.2.2]
  have p := g.2.2.2
  have b := g.2.2.1
  have h := J.jump.pos
  have z : Nonzero x := ⟨0,g.head⟩
  clear o
  cases n with
  | zero => omega
  | succ k => exact b.bottom p z

namespace Live
variable (S : Live J)

noncomputable def idx (x : W) : Nat := by
  classical
  exact if h : ∃ i, At S.l i (tag n x) then Classical.choose h else 0

theorem nd : S.l.Nodup := by
  apply S.perm.symm.nodup
  exact List.Pairwise.imp (by intro a b t e;subst b;exact Nat.lt_irrefl _ t) S.ordered.2

theorem atIdx (a : Marked J x) : At S.l (S.idx x) (tag n x) := by
  have e : ∃ i, At S.l i (tag n x) := List.mem_iff_getElem.mp (S.perm.mem_iff.mpr (a.mem S.ordered))
  unfold idx;rw [dif_pos e];exact e.choose_spec

theorem on' (a : Marked J x) : keep (J::S.q) (tag n x)=true :=
  retained.mpr ⟨x,Or.inl ⟨J,by simp,a⟩,rfl⟩

theorem off (a : Marked J x) : keep S.q (tag n x)=false :=
  clearZone S.sort S.unique a.2.1 a.2.2.2

theorem monotone {i j : Nat} {u v : Word n} (a : At S.l i u) (b : At S.l j v)
    (p : keep (J::S.q) u=true) (q : keep (J::S.q) v=true) (ij : i<j) :
    rank J.jump.pos u < rank J.jump.pos v := by
  have h := S.ordered.2.filter (keep (J::S.q))
  rw [S.pr.1] at h
  exact markedPair (R:=fun a b => rank J.jump.pos a < rank J.jump.pos b) h a b p q ij

theorem cmp (a : Marked J x) (b : Marked J y) (o : y ≺ x) : S.idx x<S.idx y := by
  have u := S.atIdx a
  have v := S.atIdx b
  have t := tagRank J.jump.pos a.2.2.2 b.2.2.2 a.head b.head o
  rcases Nat.lt_trichotomy (S.idx x) (S.idx y) with r|r|r
  · exact r
  · rw [r] at u;rw [u.uniq v] at t;omega
  have := S.monotone v u (S.on' b) (S.on' a) r;omega

theorem linked (a : Marked J x) (b : Marked J y) (o : OriginalNext n x y) :
    S.idx y=S.idx x+1 := by
  obtain ⟨i,f,g⟩ := positions (survives S.ordered o ⟨0,b.head⟩ S.pr (S.on' a) (S.on' b))
  rw [(S.atIdx a).posEq f S.nd,(S.atIdx b).posEq g S.nd]

theorem silent {i j : Nat} (a : Marked J x) (b : Marked J y)
    (i0 : S.idx x≤i) (j0 : j≤S.idx y+1)
    (zone : ∀ w, y ≼ w → w ≼ x → J.D.Zone J.m w) :
    (cut S.l i j).filter (keep S.q)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro v m onv
  obtain ⟨k,l,r,A⟩ := in_cut m
  obtain ⟨w,g,rfl⟩ := retained.mp onv
  have u : keep (J::S.q) (tag n w)=true := more onv
  have ⟨pw,hw⟩ : Per w n ∧ w 0=true := by
    rcases g with ⟨K,_,m⟩|s
    · exact ⟨m.2.2.2,m.head⟩
    exact ⟨s.2.1,s.1.head s.2.2.1⟩
  have H : S.idx x<k := by
    have p := S.atIdx a
    by_cases e : S.idx x=k
    · rw [e] at p;rw [←p.uniq A,S.off a] at onv;contradiction
    omega
  have G : k<S.idx y := by
    have p := S.atIdx b
    by_cases e : S.idx y=k
    · rw [e] at p;rw [←p.uniq A,S.off b] at onv;contradiction
    omega
  have C := S.monotone (S.atIdx a) A (S.on' a) u H
  have D := S.monotone A (S.atIdx b) u (S.on' b) G
  have p : y ≼ w := fun e => Nat.lt_asymm D (tagRank J.jump.pos b.2.2.2 pw b.head hw e)
  have q : w ≼ x := fun e => Nat.lt_asymm C (tagRank J.jump.pos pw a.2.2.2 hw a.head e)
  rw [clearZone S.sort S.unique (zone w p q) pw] at onv;contradiction

end Live
end DD.Blocks
