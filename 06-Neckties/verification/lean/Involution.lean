import Naming
namespace Literal
open Eight
variable {I : Type} {r : I → I} {n : Nat}

theorem freeIso (s : List I) (len : s.length=n) (d : s.Nodup) (c : ∀ i, i∈s)
    (e : s.map r=s.reverse) :
    Nonempty (Iso (model r) (strings n)) := by
  let a := relabel (naming s len d c)
  have h (x) : a.read (x ∘ r)=a.read x ∘ Fin.rev := reflect s len e x
  refine ⟨a.read,a.inj,a.sur,a.adj,?_⟩
  intro x y
  change orbit r x y ↔ orbit Fin.rev (a.read x) (a.read y)
  simp only [orbit,← h,← a.flip,a.eq]

theorem fixedIso (m : Nat) (p : List I) (len : p.length=2*m+1) (e : p.map r=p.reverse)
    (q : List I) (f : ∀ i∈q, r i=i) (d : (q++p).Nodup) (c : ∀ i, i∈q++p) :
    Nonempty (Iso (model r) (problem m (q.length+1))) := by
  have u : (q++p).length=2*m+1+q.length := by simp;omega
  obtain ⟨b,h⟩ := withTail m p len e q f
  let a := compose b (naming _ u d c)
  refine ⟨a.read,a.inj,a.sur,a.adj,?_⟩
  have w (x) : a.read (x ∘ r)=(extra m q.length).rev (a.read x) := h u x
  intro x y
  change orbit r x y ↔ RC (extra m q.length) (a.read x) (a.read y)
  simp only [orbit,RC,Eight.R,← w,← a.flip,a.eq,or_assoc]

theorem rangeDistinct (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j a b t
  simp [Fin.ext_iff]
  omega

/-- Every coordinate involution on a positive number of bits, with no normal-form
assumption on its input. -/
theorem classification (n : Nat) (pos : 0<n) (r : Fin n → Fin n)
    (h : ∀ i, r (r i)=i) :
    (model r).path ↔ (∃ i, r i=i) ∨ n%4=2 := by
  obtain ⟨p,q,z,f,g⟩ := splitPairs h _ (rangeDistinct n) (fun _ _ => List.mem_finRange _)
  have j : r ∘ r=id := funext h
  have ne : ∀ i∈(p.map r).reverse, r i≠i := by
    intro i t
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp t)
    rw [h]
    exact Ne.symm (g _ m)
  cases q with
  | nil =>
    let a := p ++ (p.map r).reverse
    have c : ∀ i, i∈a := fun i => z.mem_iff.mpr (List.mem_finRange i)
    have b : ¬ ∃ i, r i=i := by
      rintro ⟨i,e⟩
      rcases List.mem_append.mp (c i) with m|m
      · exact g i m e
      exact ne i m e
    have t : a.length=n := z.length_eq.trans (List.length_finRange)
    have m : a.map r=a.reverse := by simp [a,List.map_reverse,List.map_map,j]
    obtain ⟨u⟩ := freeIso a t (z.nodup_iff.mpr (rangeDistinct n)) c m
    have v : (strings n).path ↔ n%4≠0 := neckties n pos
    simp [a] at t
    rw [u.paths,v,or_iff_right b]
    omega
  | cons x q =>
    have w := f x (by simp)
    have a : (q ++ (p ++ x :: (p.map r).reverse)).Perm (List.finRange n) :=
      (List.perm_middle.append_left q).trans (List.perm_middle.trans z)
    have b : (p ++ x :: (p.map r).reverse).length=2*p.length+1 := by simp;omega
    have t : (p ++ x :: (p.map r).reverse).map r=(p ++ x :: (p.map r).reverse).reverse := by
      simp [List.map_reverse,List.map_map,j,w]
    obtain ⟨e⟩ := fixedIso p.length _ b t q (fun i k => f i (by simp [k]))
      (a.nodup_iff.mpr (rangeDistinct n)) (fun i => a.mem_iff.mpr (List.mem_finRange i))
    exact iff_of_true (e.paths.mpr ((Eight.classification _ _ (by omega)).mpr
      (.inl (by omega)))) (.inl ⟨x,w⟩)
end Literal
