import Weight

/-! Finite signed sums over explicit lists. These lemmas are independent of
the existence of any Gray path. -/
namespace W1
open Classical
noncomputable section
variable {I J : Type} {l : List I}

def T (l : List I) (f : I → Int) := (l.map f).sum

@[simp] theorem T_nil (f : I → Int) : T [] f=0 := rfl
@[simp] theorem T_cons (i : I) (l : List I) (f : I → Int) : T (i::l) f=f i+T l f := by simp [T]

theorem T_congr {f g : I → Int} (e : ∀ i ∈ l, f i=g i) : T l f=T l g :=
  congrArg List.sum (List.map_congr_left e)

theorem T_app (l r : List I) (f : I → Int) : T (l++r) f=T l f+T r f := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,Int.add_assoc]

theorem T_add (l : List I) (f g : I → Int) : T l (fun i => f i+g i)=T l f+T l g := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [T_cons,ih];omega

theorem T_mul (l : List I) (f : I → Int) (a : Int) : T l (fun i => a*f i)=a*T l f := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,Int.mul_add]

theorem T_times (l : List I) (f : I → Int) (a : Int) : T l (fun i => f i*a)=T l f*a := by
  rw [T_congr (g:=fun i => a*f i) (fun _ _ => Int.mul_comm _ _),T_mul,Int.mul_comm]

theorem T_const (l : List I) (a : Int) : T l (fun _ => a)=l.length*a := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,Int.add_mul,Int.add_comm]

theorem T_swap (l : List I) (m : List J) (f : I → J → Int) :
    T l (fun i => T m (f i))=T m (fun j => T l (fun i => f i j)) := by
  induction l with
  | nil => simp [T_const]
  | cons i l ih =>
    simp only [T_cons,ih]
    rw [T_add]

theorem T_perm {r : List I} (h : l.Perm r) (f : I → Int) : T l f=T r f := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp [ih]
  | swap => simp only [T_cons];omega
  | trans _ _ a b => exact a.trans b

theorem permND {r : List I} (p : l.Nodup) (q : r.Nodup) (e : ∀ i, i∈l ↔ i∈r) : l.Perm r := by
  have count : ∀ s : List I, s.Nodup → ∀ i, s.count i=if i∈s then 1 else 0 := by
    intro s
    induction s with
    | nil => simp
    | cons j s ih =>
      intro h i
      obtain ⟨a,b⟩ := List.nodup_cons.mp h
      by_cases w : i=j
      · subst j; simp [a,ih b]
      simp [w,Ne.symm w,ih b]
  exact List.perm_iff_count.mpr (fun i => by rw [count l p,count r q];simp only [e])

theorem T_map {r : List J} (p : l.Nodup) (q : r.Nodup) (u : I → J)
    (inj : ∀ i∈l, ∀ j∈l, u i=u j → i=j) (m : ∀ j, j∈r ↔ ∃ i∈l, u i=j) (f : J → Int) :
    T r f=T l (fun i => f (u i)) := by
  have v : (l.map u).Nodup := List.pairwise_map.mpr (p.imp_of_mem (fun a b ne w => ne (inj _ a _ b w)))
  rw [T_perm (permND q v (fun i => by rw [m,List.mem_map]))]
  simp [T,Function.comp_def]

theorem T_filter (l : List I) (p : I → Prop) [DecidablePred p] (f : I → Int) :
    T (l.filter (fun i => decide (p i))) f=T l (fun i => if p i then f i else 0) := by
  induction l with
  | nil => simp
  | cons i l ih => by_cases g : p i <;> simp [ih,g]

theorem T_solo {i : I} (p : l.Nodup) (a : i∈l) (f : I → Int) (z : ∀ j∈l, j≠i → f j=0) :
    T l f=f i := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem a
  obtain ⟨_,d,k⟩ := List.pairwise_append.mp p
  have t := (List.pairwise_cons.mp d).1
  have g : T u f=T u (fun _ => 0) := T_congr (fun j m => z j (by simp [m]) (k _ m _ (by simp)))
  have w : T v f=T v (fun _ => 0) := T_congr (fun j m => z j (by simp [m]) (Ne.symm (t _ m)))
  rw [T_app,T_cons,g,w];simp [T_const]

theorem T_nonneg {f : I → Int} (h : ∀ i∈l, 0≤f i) : 0≤T l f := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have := ih (fun j m => h _ (by simp [m]))
    have := h i (by simp)
    rw [T_cons];omega

theorem T_le {f : I → Int} {i : I} (h : ∀ i∈l, 0≤f i) (a : i∈l) : f i≤T l f := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem a
  have x : 0≤T u f := T_nonneg (fun j m => h _ (by simp [m]))
  have y : 0≤T v f := T_nonneg (fun j m => h _ (by simp [m]))
  rw [T_app,T_cons];omega

theorem thin (l : List I) : ∃ r : List I, r.Nodup ∧ ∀ i, i∈r ↔ i∈l := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨r,p,q⟩ := ih
    by_cases e : i∈r
    · refine ⟨r,p,?_⟩
      intro j
      by_cases g : j=i
      · simp [g,e]
      simp [g,q]
    exact ⟨i::r,List.nodup_cons.mpr ⟨e,p⟩,by simp [q]⟩

def sign (k : Nat) : Int := if k%2=0 then 1 else -1

theorem sign_add (a b) : sign (a+b)=sign a*sign b := by
  unfold sign;split <;> split <;> split <;> omega

theorem sumSigns (k b : Nat) : 0≤T (List.range b) (fun i => sign (k*i)) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    match b with
    | 0 => simp
    | 1 => simp [List.range_succ,sign]
    | j+2 =>
      have r := ih j (by omega)
      rw [List.range_succ,T_app,List.range_succ,T_app]
      simp only [T_cons,T_nil,Nat.mul_succ,sign_add]
      by_cases t : k%2=0
      · have g : sign (k*j)=1 := by simp [sign,Nat.mul_mod k j 2,t]
        rw [g,show sign k=1 by simp [sign,t]];omega
      have g : sign k= -1 := by simp [sign,t]
      rw [g];omega
end
end W1
