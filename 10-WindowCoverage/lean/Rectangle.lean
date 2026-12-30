import Line
namespace Line

def Built (x : W) (m : Nat) (p : Pred) :=
  (∃ y, Walk x y m p) ∧
  (∃ D : List W, D.Nodup ∧ D.length=m ∧ ∀ u, u ∈ D ↔ p u)

theorem Built.unit : Built [] 1 (fun w => w=[]) :=
  ⟨⟨_,.one _⟩,⟨[[]],by simp,rfl,by simp⟩⟩

theorem Built.rename {x : W} {m : Nat} {p t : Pred} (b : Built x m p)
    (h : ∀ u, p u ↔ t u) : Built x m t :=
  (show p=t from funext fun u => propext (h u)) ▸ b

theorem Built.prepend {x : W} {m : Nat} {p : Pred} (b : Built x m p)
    (s n : Nat) (hn : 0 < n) :
    Built (s::x) (n*m) (fun w => ∃ a v, s ≤ a ∧ a < s+n ∧ p v ∧ w=a::v) := by
  obtain ⟨y,t⟩ := b.1
  obtain ⟨L,d,h,r⟩ := b.2
  have nodup := List.nodup_range' (s:=s) (n:=n) 1
  obtain ⟨D,f,g,e⟩ := rangeRows _ nodup d
  rw [List.length_range',h] at g
  have snake' : ∃ z, Walk (s::x) z (n*m) (rows (List.range' s n) p) := by
    have eq : (List.range' s n).length = n := List.length_range'
    have i : ∃ l, List.range' s n = s::l := by
      cases n with
      | zero => omega
      | succ n => exact ⟨_,rfl⟩
    obtain ⟨l,i⟩ := i
    rw [i] at nodup eq ⊢
    rw [← eq]
    exact snake s l nodup t
  have R : Built (s::x) (n*m) (rows (List.range' s n) p) :=
    ⟨snake',D,f,g,by simpa [r,rows] using e⟩
  apply R.rename
  intro w
  unfold rows
  constructor
  · rintro ⟨a,ha,v,hv,hw⟩
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp ha
    exact ⟨a,v,by omega,by omega,hv,hw⟩
  · rintro ⟨a,v,i,j,pv,hw⟩
    exact ⟨a,List.mem_range'.mpr ⟨a-s,by omega,by omega⟩,v,pv,hw⟩

@[simp] theorem valid_nil (q : Nat) : valid q [] := by simp [valid]
@[simp] theorem valid_cons (q a : Nat) (v : W) : valid q (a::v) ↔ a < q ∧ valid q v := by
  simp [valid]
@[simp] theorem valid_append (q : Nat) (v w : W) : valid q (v++w) ↔ valid q v ∧ valid q w := by
  simp [valid];grind
theorem valid_Z {q : Nat} (hq : 0 < q) (k : Nat) : valid q (Z k) := by
  intro a ha
  have := List.eq_of_mem_replicate ha
  omega

def words (q k : Nat) : Pred := fun w => w.length=k ∧ valid q w

theorem fromRight {x : W} {m q : Nat} {p : Pred} (b : Built x m p) (hq : 0 < q) (i : Nat) :
    Built (Z i++x) (q^i*m) (fun w => ∃ v t, words q i v ∧ p t ∧ w=v++t) := by
  induction i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact b.rename (by simp [words,and_assoc])
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ q, Nat.mul_assoc]
    apply (ih.prepend 0 q hq).rename
    intro w
    constructor
    · rintro ⟨a,v,_,ha,⟨u,t,⟨len,g⟩,h,rfl⟩,rfl⟩
      exact ⟨a::u,t,⟨by simp [len],by simp [g];omega⟩,h,rfl⟩
    · rintro ⟨v,t,⟨len,g⟩,h,rfl⟩
      cases v with
      | nil => simp at len
      | cons a v =>
        obtain ⟨ha,hv⟩ := (valid_cons _ _ _).mp g
        exact ⟨a,v++t,Nat.zero_le _,by omega,⟨v,t,⟨by simpa using len,hv⟩,h,rfl⟩,rfl⟩

theorem allWords (q k : Nat) (hq : 0 < q) : Built (Z k) (q^k) (words q k) := by
  have t := fromRight Built.unit hq k
  simp at t
  exact t

def ends (q i : Nat) : Pred := fun w =>
  ∃ a v b, 0 < a ∧ a < q ∧ words q i v ∧ 0 < b ∧ b < q ∧ w=a::(v++[b])

theorem endWords (q i : Nat) (hq : 2 ≤ q) :
    Built (1::(Z i++[1])) ((q-1)^2*q^i) (ends q i) := by
  have t := Built.unit.prepend 1 (q-1) (by omega)
  have r := (fromRight (q:=q) t (by omega) i).prepend 1 (q-1) (by omega)
  rw [show (q-1)^2*q^i = (q-1)*(q^i*((q-1)*1)) by grind]
  apply r.rename
  intro w
  constructor
  · rintro ⟨a,u,ha,ga,⟨v,t,hv,⟨b,l,hb,gb,rfl,rfl⟩,rfl⟩,rfl⟩
    exact ⟨a,v,b,ha,by omega,hv,hb,by omega,rfl⟩
  · rintro ⟨a,v,b,ha,ga,hv,hb,gb,rfl⟩
    exact ⟨a,_,ha,by omega,⟨v,[b],hv,⟨b,[],hb,by omega,rfl,rfl⟩,rfl⟩,rfl⟩
end Line
