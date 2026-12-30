import Lift
namespace DD
variable {n : Nat} {hn : 0<n}

/-- Number of enabled positions in an n-bit word. -/
def weight (a : Word n) := ((List.finRange n).filter a).length
def band (r : Nat) (a : Word n) := r ≤ weight a ∧ weight a ≤ n-r
def Spans (hn : 0<n) (r : Nat) (l : List (Word n)) :=
  (l.map (rep hn)).Nodup ∧
  (∀ a, a ∈ l → band r a) ∧ (∀ a, band r a → rep hn a ∈ l.map (rep hn))
def BandCycle (hn : 0<n) (r : Nat) :=
  ∃ l : List (Word n), 3 ≤ l.length ∧ Spans hn r l ∧
    ∃ a b, Route (OrbAdj hn) a l b ∧ OrbAdj hn b a

theorem OrbAdj.symm (a b : Word n) (g : OrbAdj hn a b) : OrbAdj hn b a := by
  obtain ⟨i,j,k,t,h,d⟩ := g
  exact ⟨j,i,k,t,Ne.symm h,fun l u v => (d l u v).symm⟩

theorem nodup_map {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun t => h.1 (List.mem_map.mpr ⟨_,t,rfl⟩),ih h.2⟩

/-- An all-length implication for the necklace graph. The hypotheses concern
the original order, before any suffix reversal is performed. -/
theorem X09_from_pivots {r : Nat} {a b c d : Word n} {l m : List (Word n)}
    (sz : 3 ≤ (l++m).length) (span : Spans hn r (l++m))
    (z : Pivots (OrbAdj hn) a l b d) (tail : Route (OrbAdj hn) c m d)
    (edge : OrbAdj hn b c) : BandCycle hn r := by
  obtain ⟨w,t,p,_,_,u,v⟩ := (z.closes OrbAdj.symm tail edge).cycle (nodup_map span.1)
  have q := p.map (rep hn)
  refine ⟨w,by rwa [p.length_eq],⟨q.nodup_iff.mpr span.1,?_,?_⟩,a,t,u,v⟩
  · exact fun x h => span.2.1 x (p.mem_iff.mp h)
  exact fun x h => q.mem_iff.mpr (span.2.2 x h)

theorem P17_from_repair {l m : List (Word n)} {a b : Word n}
    (span : Spans hn 0 l) (permutation : m.Perm l)
    (path : Route (OrbAdj hn) a m b) : ∃ t, Code hn t := by
  have p := permutation.map (rep hn)
  refine lift_code hn m path.walk (p.nodup_iff.mpr span.1) ?_
  intro x
  apply p.mem_iff.mpr
  apply span.2.2
  refine ⟨Nat.zero_le _,?_⟩
  simpa using (List.length_filter_le x (List.finRange n))
end DD
