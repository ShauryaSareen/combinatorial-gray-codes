import ThirdEdges
import FineExc
import BandApp
import Theorem4
/-! F1-05. The r = 3 band cycle with Property S, and its lifts to larger alphabets. -/
open DD Flux
open Board4
namespace W1
variable {n : Nat} {hn : 0<n}

/-- `X09_from_switches` for any symmetric edge relation, with the orientation kept: here `FineAdj`. -/
theorem fine_from_switches {r : Nat} {A B : List (DD.Word n)} {R T : List (Arc (DD.Word n))}
    (span : Spans hn r (A++B)) (sz : 3≤(A++B).length)
    (board : Board R T) (bal : Twice A B R) (h : Joined (A++B) T)
    (edges : ∀ e∈T, FineAdj hn e.1 e.2) : Opus02.FineBand hn r := by
  have ns := DD.nodup_map span.1
  obtain ⟨W,s,d,t,j⟩ := connectedRounding board bal h ns sz
  obtain ⟨u,a,b,p,v,w⟩ := circuit (regular d ns t.1 t.2) j ns (by intro h;rw [h] at sz;simp at sz)
  have q := p.map (rep hn)
  have E : ∀ a b, Flux.Link W a b → FineAdj hn a b := by
    intro a b g
    rcases g with g|g
    · exact edges _ (s g)
    exact FineAdj.swap (edges _ (s g))
  exact ⟨u,by rwa [p.length_eq],⟨q.nodup_iff.mpr span.1,fun x m => span.2.1 x (p.subset m),
    fun x hx => q.symm.subset (span.2.2 x hx)⟩,a,b,mono v E,E _ _ w⟩

theorem FineAdj.plain {a b : DD.Word n} (h : FineAdj hn a b) : OrbAdj hn a b := by
  obtain ⟨i,j,h⟩ := h;exact ⟨i,j,h.1⟩

/-- Every edge offered by the board of the r = 3 proof is a `FineAdj` edge once the repaired path is. -/
theorem board_fine {mm : Nat} {Q P : List (DD.Word n)} (pr : Prot hn Q P) (n17 : 17≤n) (o : n=2*mm+1)
    (exc : ∀ x, n=3*(x+1) → Chain5 n x P) (w : Walk (FineAdj hn) P) :
    ∀ e∈boardT n P, FineAdj hn e.1 e.2 := by
  have F := facts_ok pr n17 o exc
  have near : ∀ {u v}, Near P u v → FineAdj hn u v := by
    rintro u v (⟨a,b,e⟩|⟨a,b,e⟩)
    · exact w u v a b e
    exact FineAdj.swap (w v u a b e)
  intro e h
  unfold boardT at h
  rcases List.mem_append.mp h with h|h
  · unfold choiceArcs up at h
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp h
    obtain ⟨s,ms,mz⟩ := List.mem_flatMap.mp mz
    have st : ∀ y∈s.straight, FineAdj hn (zw n y.1) (zw n y.2) := fun y my =>
      near (F.straightIn (zw n y.1,zw n y.2)
        (List.mem_map.mpr ⟨y,List.mem_flatMap.mpr ⟨s,ms,my⟩,rfl⟩)).1
    have v := val_sw n17 o ms
    have t := switch_two n17 o ms
    have p := fun {X : Z} (a : Two X) (b : Opus03.Valid n X) => a.pair b.sum hn
    simp only [Sw.all,List.mem_cons,List.not_mem_nil,or_false] at mz
    rcases mz with rfl|rfl|rfl|rfl
    · exact st _ (by simp [Sw.straight])
    · exact st _ (by simp [Sw.straight])
    · exact fineOf (F.altOk s ms).1 (p t.1.1 v.1.1) (p t.2.2 v.2.2)
    · exact fineOf (F.altOk s ms).2 (p t.2.1 v.2.1) (p t.1.2 v.1.2)
  rcases List.mem_append.mp h with h|h
  · exact near (edges_proper F.walk (List.mem_filter.mp h).1).1
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,b⟩ := add_pairs n17 o z mz hn
  exact fineOf (F.addOk _ h).1 a b

/-- **r = 3 with Property S**, every odd `n ≥ 17`. -/
theorem fine_three (hn : 0<n) (n17 : 17≤n) (odd : n%2=1) : Opus02.FineBand hn 3 := by
  obtain ⟨Q,P,pr,exc,w⟩ := fine_path_exists hn n17 odd
  have o : n=2*(n/2)+1 := by omega
  have v := Board4.valid pr n17 o exc
  obtain ⟨_,_,_,_,pl⟩ := Board4.linked pr n17 o exc
  exact fine_from_switches v.span v.size v.choices v.degree pl.joined (board_fine pr n17 o exc w)

end W1
