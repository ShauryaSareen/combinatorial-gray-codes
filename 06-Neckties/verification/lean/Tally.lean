import Even
namespace Eight.Count
open DD
variable {A : Type}
def sum (f : A → Int) : List A → Int
| [] => 0
| x::l => f x + sum f l

theorem cat (f : A → Int) (l m : List A) : sum f (l++m)=sum f l+sum f m := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [List.cons_append,sum,ih];omega

theorem cancel (f : A → Int) (T : A → A) (inv : ∀ x, T (T x)=x)
    (dif : ∀ x, T x≠x) (rev : ∀ x, f (T x)= -f x) (l : List A)
    (nd : l.Nodup) (full : ∀ x∈l, T x∈l) : sum f l=0 := by
  cases l with
  | nil => rfl
  | cons x l =>
    have h := full x (by simp)
    have a : T x ∈ l := (List.mem_cons.mp h).resolve_left (dif x)
    obtain ⟨p,q,rfl⟩ := List.append_of_mem a
    have d := List.nodup_cons.mp nd
    have g := List.nodup_append.mp d.2
    have k := List.nodup_cons.mp g.2.1
    have ns : (p++q).Nodup := List.nodup_append.mpr
      ⟨g.1,k.2,fun i m j n => g.2.2 i m j (List.mem_cons_of_mem _ n)⟩
    have cl : ∀ y∈p++q, T y∈p++q := by
      intro y hy
      have e := full y (by simp at hy ⊢;grind)
      simp at e
      simp
      rcases e with j|j|j|j
      · have w : T x=y := by rw [←j,inv]
        rw [←w] at hy
        rcases List.mem_append.mp hy with r|r
        · exact (g.2.2 _ r _ (by simp) rfl).elim
        exact (k.1 r).elim
      · exact .inl j
      · have w : y=x := by rw [←inv y,j,inv]
        exact (d.1 (by rw [w] at hy;simp at hy ⊢;grind)).elim
      exact .inr j
    have z := cancel f T inv dif rev (p++q) ns cl
    rw [cat] at z
    rw [sum,cat,sum,rev];omega
termination_by l.length
decreasing_by simp_all only [List.length_append,List.length_cons];omega

theorem bound (E : A → A → Prop) (f : A → Int) (lim : ∀ a, f a≤1)
    (opp : ∀ a b, E a b → f a+f b=0) (l : List A) (w : Walk E l) :
    sum f l≤1 := by
  match l with
  | [] => simp [sum]
  | [a] => simpa [sum] using lim a
  | a::b::l =>
    have s := opp a b (w _ _ [] l rfl)
    have t := bound E f lim opp l (fun x y u v h => w _ _ (a::b::u) v (by simp [h]))
    rw [sum,sum];omega

theorem lower (f : A → Int) (pos : ∀ x, 0≤f x) (l : List A) {x y z : A}
    (a : x∈l) (b : y∈l) (c : z∈l) (d : x≠y) (e : x≠z) (g : y≠z) :
    f x+f y+f z≤sum f l := by
  classical
  have nn : ∀ m, 0≤sum f m := by
    intro m;induction m with
    | nil => exact Int.le_refl 0
    | cons i m t => rw [sum];have := pos i;omega
  have one : ∀ u m, u∈m → f u≤sum f m := by
    intro u m h
    obtain ⟨p,q,rfl⟩ := List.append_of_mem h
    rw [cat,sum];have := nn p;have := nn q;omega
  have two : ∀ i j m, i≠j → i∈m → j∈m → f i+f j≤sum f m := by
    intro i j m ij hi hj
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hi
    have k : j∈p++q := by simp [Ne.symm ij] at hj ⊢;exact hj
    have := one j _ k
    rw [cat] at this;rw [cat,sum];omega
  obtain ⟨p,q,rfl⟩ := List.append_of_mem a
  have k := two y z (p++q) g (by simpa [Ne.symm d] using b) (by simpa [Ne.symm e] using c)
  rw [cat] at k;rw [cat,sum];omega
end Eight.Count
