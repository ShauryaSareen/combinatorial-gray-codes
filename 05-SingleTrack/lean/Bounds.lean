import Symmetry

namespace Tracks

def cube : Nat → List (List Bool)
| 0 => [[]]
| n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

theorem cube_size (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube,ih,Nat.pow_succ]; omega

theorem map_nodup {α β : Type} {l : List α} {f : α → β} (h : l.Nodup)
    (g : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a=b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro e
      obtain ⟨b,hb,k⟩ := List.mem_map.mp e
      have t := g b (by simp [hb]) a (by simp) k
      exact h.1 (t ▸ hb)
    · exact ih h.2 (fun x hx y hy => g x (by simp [hx]) y (by simp [hy]))

theorem cube_nodup (n : Nat) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube,List.nodup_append]
    refine ⟨map_nodup ih ?_, map_nodup ih ?_, ?_⟩
    · simp
    · simp
    · intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      simp

theorem cube_mem {n : Nat} {w : List Bool} : w ∈ cube n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [cube]
  | succ n ih =>
    cases w with
    | nil => simp [cube]
    | cons b t => cases b <;> simp [cube,ih]

theorem count_subset {α : Type} [DecidableEq α] {l r : List α}
    (h : l.Nodup) (g : ∀ a, a ∈ l → a ∈ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    have hr := g a (by simp)
    have he := ih (r:=r.erase a) hl (by
      intro b hb
      have hn : b ≠ a := by rintro rfl;exact ha hb
      exact (List.mem_erase_of_ne hn).mpr (g b (by simp [hb])))
    rw [List.length_erase_of_mem hr] at he
    have hn : r ≠ [] := by rintro rfl; simp at hr
    have hp : 0 < r.length := by cases r <;> simp_all
    simp only [List.length_cons]
    omega

def bits (w : List Bool) : Signal := fun i => w[i]?.getD false

def tab (n : Nat) (x : Signal) := (List.range n).map x

theorem bits_tab {i n : Nat} (h : i<n) (x : Signal) : bits (tab n x) i = x i := by
  simp [bits,tab,h]

theorem word_eq {w v : List Bool} (h : w.length=v.length)
    (g : ∀ i, i<w.length → bits w i = bits v i) : w=v := by
  apply List.ext_getElem h
  intro i hi hj
  simpa [bits,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using g i hi

variable {n P : Nat}
def visited (C : Code n P) := (List.range P).map (fun t => tab n (row C t))

theorem visited_nodup (C : Code n P) : (visited C).Nodup := by
  apply map_nodup List.nodup_range
  intro a ha b hb he
  have h := C.sep a b (by
    intro i hi
    change row C a i = row C b i
    rw [← bits_tab hi (row C a),← bits_tab hi (row C b), he])
  rwa [Nat.mod_eq_of_lt (List.mem_range.mp ha), Nat.mod_eq_of_lt (List.mem_range.mp hb)] at h

theorem capacity (C : Code n P) (missing : List (List Bool))
    (hn : missing.Nodup) (hw : ∀ w, w ∈ missing → w.length=n)
    (hm : ∀ w, w ∈ missing → ∀ t, t<P → tab n (row C t) ≠ w) :
    P + missing.length ≤ 2^n := by
  have h : (visited C ++ missing).Nodup := by
    refine List.nodup_append.mpr ⟨visited_nodup C,hn,?_⟩
    intro a ha b hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact hm b hb t (List.mem_range.mp ht)
  have g : ∀ a, a ∈ visited C ++ missing → a ∈ cube n := by
    intro a ha
    apply cube_mem.mpr
    rcases List.mem_append.mp ha with e|e
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp e
      simp [tab]
    · exact hw a e
  simpa [visited,cube_size] using count_subset h g

def copy (n : Nat) (ρ : Nat → Nat) (z : Signal) (w : List Bool) :=
  tab n (fun i => bits w (ρ i) ^^ z i)

def Onto (n m : Nat) (ρ : Nat → Nat) := ∀ j, j<m → ∃ i, i<n ∧ ρ i=j

theorem copy_inj {m : Nat} {ρ : Nat → Nat} (hs : Onto n m ρ) (z : Signal)
    {a b : List Bool} (ha : a ∈ cube m) (hb : b ∈ cube m)
    (he : copy n ρ z a = copy n ρ z b) : a=b := by
  have la := cube_mem.mp ha
  have lb := cube_mem.mp hb
  apply word_eq (la.trans lb.symm)
  intro j hj
  obtain ⟨i,hi,e⟩ := hs j (by omega)
  have t := congrArg (fun w => bits w i) he
  simp only [copy,bits_tab hi,e] at t
  cases h : z i <;> simp [h] at t <;> exact t

def Fixes (n : Nat) (π : Nat → Nat) (z x : Signal) :=
  ∀ i, i<n → x i = (x (π i) ^^ z i)

theorem avoided {C : Code n P} {d : Nat} {π : Nat → Nat} {z : Signal}
    (h : Signed C d π z) (hd : ¬ P ∣ d) (t : Nat) :
    ¬ Fixes n π z (row C t) := by
  intro hf
  have e := C.sep (t+d) t (by
    intro i hi
    change C.f (t+d+C.a i) = _
    rw [h i hi]
    exact (hf i hi).symm)
  obtain ⟨u,v,hu⟩ := Nat.mod_eq_mod_iff.mp e
  have t0 : d%P=0%P := Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩
  exact hd (Nat.dvd_of_mod_eq_zero (by simpa using t0))

theorem blockBound {C : Code n P} {d m : Nat} {π ρ : Nat → Nat} {z s : Signal}
    (h : Signed C d π z) (hd : ¬ P ∣ d) (hp : ∀ i, i<n → π i<n)
    (hs : Onto n m ρ)
    (stable : ∀ i, i<n → ρ (π i)=ρ i)
    (sign : ∀ i, i<n → (s (π i) ^^ z i) = s i) :
    P + 2^m ≤ 2^n := by
  have hn : ((cube m).map (copy n ρ s)).Nodup :=
    map_nodup (cube_nodup m) (fun _ ha _ hb => copy_inj hs s ha hb)
  have hw : ∀ w, w ∈ (cube m).map (copy n ρ s) → w.length=n := by
    intro w hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    simp [copy,tab]
  have hm : ∀ w, w ∈ (cube m).map (copy n ρ s) → ∀ t, t<P → tab n (row C t) ≠ w := by
    intro w hw t _ he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    apply avoided h hd t
    intro i hi
    rw [← bits_tab hi (row C t),← bits_tab (hp i hi) (row C t),he]
    simp only [copy,bits_tab hi,bits_tab (hp i hi),stable i hi,Bool.xor_assoc,sign i hi]
  simpa [cube_size] using capacity C _ hn hw hm

theorem oddUpper (C : Code n P) (hn : 1<n) (ho : n%2=1) : P ≤ 2^n - 2 := by
  have cap : P ≤ 2^n := by
    simpa using capacity C [] (by simp) (by simp) (by simp)
  have cp : Nat.Coprime n 2 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec,ho]
    rfl
  have ne : P ≠ 2^n := by
    intro he
    have h : n ∣ 2^n := he ▸ (Nat.dvd_trans (Nat.dvd_mul_left n 2) (periodDiv C))
    have e := Nat.gcd_eq_left h
    rw [(cp.pow_right n).gcd_eq_one] at e
    omega
  have hP := Nat.dvd_trans (Nat.dvd_mul_right 2 n) (periodDiv C)
  have h2 : 2 ∣ 2^n := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  omega

end Tracks
