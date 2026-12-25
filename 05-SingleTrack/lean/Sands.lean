import Power
namespace Gray06F
open Tracks Gray06E
variable {n N p k P : Nat} {α : Type} {f : Nat → α}

def Per (f : Nat → α) (s : Nat) := ∀ t, f (t+s) = f t

theorem mulPer (h : Per f n) (m : Nat) : Per f (n*m) := by
  intro t
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,h,ih]

theorem gcdPer (x : Per f n) (y : Per f N) : Per f (n.gcd N) := by
  induction n using Nat.strongRecOn generalizing N with
  | ind n ih =>
    by_cases z : n=0
    · subst n; simpa
    rw [Nat.gcd_rec]
    refine ih (N%n) (Nat.mod_lt _ (by omega)) ?_ x
    intro t
    specialize y t
    conv at y => lhs; arg 1; arg 2; rw [←Nat.mod_add_div N n]
    rw [←Nat.add_assoc,mulPer x] at y
    exact y

theorem modPer (h : Per f n) (t : Nat) : f (t%n)=f t := by
  have q := mulPer h (t/n) (t%n)
  rw [Nat.mod_add_div] at q
  exact q.symm

theorem periodCount {a : Nat → Nat} (h : Per a n) (m : Nat) :
    cnt a (n*m) = cnt a n * m := by
  have add (i j : Nat) : cnt a (i+j) = cnt a i + cnt (fun x => a (x+i)) j := by
    induction j with
    | zero => simp [cnt]
    | succ j ih =>
      rw [←Nat.add_assoc,cnt,ih,cnt,Nat.add_comm j i,Nat.add_assoc]
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [Nat.mul_succ,add,ih,Nat.mul_succ]
    exact congrArg _ (cntEq (fun i _ => mulPer h m i))

def heads (n N : Nat) (a : Nat → Nat) (x : Nat) :=
  cnt (fun i => if a i % N = x % N then 1 else 0) n

theorem headCount (hN : 0<N) (a : Nat → Nat) (n : Nat) : cnt (heads n N a) N = n := by
  unfold heads
  rw [exchange]
  have eq : ∀ i, cnt (fun j => if a i % N = j % N then 1 else 0) N = 1 := by
    intro i
    apply Eq.trans _ (cntOne (Nat.mod_lt (a i) hN))
    exact cntEq (fun j hj => by rw [Nat.mod_eq_of_lt hj])
  have c := cntEq (f:=fun i => cnt (fun j => if a i % N = j % N then 1 else 0) N)
    (g:=fun _ => 1) (k:=n) (fun i _ => eq i)
  simpa [cntConst] using c

theorem hits (x : Nat) (a : Nat → Nat) :
    0 < heads n N a x ↔ ∃ i, i<n ∧ a i%N=x%N := by
  unfold heads
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt]
    by_cases e : a n%N=x%N
    · simp only [if_pos e]
      exact ⟨fun _ => ⟨n,by omega,e⟩,fun _ => by omega⟩
    rw [if_neg e,Nat.add_zero,ih]
    constructor
    · rintro ⟨i,hi,v⟩; exact ⟨i,by omega,v⟩
    rintro ⟨i,hi,v⟩
    exact ⟨i,by have : i≠n := by rintro rfl; exact e v
                omega,v⟩

def Tiles (n : Nat) (a : Nat → Nat) (b : Nat → Bool) :=
  ∀ t, ∃ i, i<n ∧ b (t+a i)=true ∧ ∀ j, j<n → b (t+a j)=true → i=j

def Periodic (N : Nat) (f : Nat → α) := ∃ d, 0<d ∧ d<N ∧ Per f d

-- Sands, cyclic version. Heads are indexed with a plus sign, i.e. the tile is -A.
def Sands (p k : Nat) : Prop :=
  ∀ (N : Nat) (a : Nat → Nat) (b : Nat → Bool), 0<N → Per b N →
    Tiles (p^k*p) a b → Periodic N b ∨ Periodic N (heads (p^k*p) N a)

theorem reduced (hP : 0<P) {b : Nat → Bool} (per : Per b P)
    (h : ∀ d, Per b d → P ∣ 2*d) :
    ∃ N, 0<N ∧ N ∣ P ∧ Per b N ∧ ¬Periodic N b := by
  have half (d) (hd : 0<d) (dl : d<P) (u : Per b d) : 2*d=P := by
    obtain ⟨m,em⟩ := h d u
    have : m<2 := by
      apply Classical.byContradiction; intro z
      have l := Nat.mul_le_mul_left P (show 2≤m by omega)
      omega
    have : m=1 := by
      by_cases e : m=0
      · subst m; simp at em;omega
      omega
    rw [this,Nat.mul_one] at em
    exact em
  by_cases hb : Periodic P b
  · obtain ⟨d,hd,dl,u⟩ := hb
    have e := half d hd dl u
    refine ⟨d,hd,⟨2,by omega⟩,u,?_⟩
    rintro ⟨j,hj,jl,v⟩
    have := half j hj (by omega) v
    omega
  exact ⟨P,hP,Nat.dvd_refl _,per,hb⟩

theorem orderDivides (hN : 0<N) {a : Nat → Nat} (h : Periodic N (heads n N a)) :
    ∃ g m, 1<m ∧ N=g*m ∧ m ∣ n ∧ Per (heads n N a) g := by
  obtain ⟨d,hd,dl,u⟩ := h
  have v : Per (heads n N a) N := by intro t; simp [heads,Nat.add_mod_right]
  have w := gcdPer u v
  obtain ⟨m,em⟩ := Nat.gcd_dvd_right d N
  have c := periodCount w m
  rw [←em,headCount hN] at c
  have gl := Nat.le_of_dvd hd (Nat.gcd_dvd_left d N)
  have hm : 1<m := by
    by_cases z : m=0
    · subst m; simp at em; omega
    by_cases z : m=1
    · subst m; simp at em; omega
    omega
  exact ⟨_,m,hm,em,⟨_,c.trans (Nat.mul_comm _ _)⟩,w⟩

theorem sands_reduction (hp : PrimeDiv p) (sands : Sands p k) : ReducedSands p k := by
  intro P a b hP dv per hi tile
  obtain ⟨N,hN,NP,bp,na⟩ := reduced hP per hi
  obtain ⟨g,m,hm,em,md,hg⟩ := orderDivides hN ((sands N a b hN bp tile).resolve_left na)
  have pos : 0<p := by have := hp.1;omega
  have pm : p ∣ m := by
    obtain ⟨u,eu⟩ := md
    have hu : 0<u := by
      have w := Nat.mul_pos (Nat.pow_pos pos (n:=k)) pos
      by_cases z : u=0
      · rw [z,Nat.mul_zero] at eu;omega
      omega
    have ul := Nat.mul_lt_mul_of_pos_right hm hu
    rw [Nat.one_mul,←eu] at ul
    obtain ⟨c,hc⟩ := proper_factor hp ((Nat.mul_comm u m).trans eu.symm) ul
    rw [hc,Nat.mul_assoc,Nat.mul_comm m u] at eu
    exact ⟨c,by rw [Nat.mul_comm];exact (Nat.eq_of_mul_eq_mul_left hu eu).symm⟩
  obtain ⟨w,ew⟩ := pm
  obtain ⟨s,es⟩ := NP
  have step : P/p=g*(w*s) := by
    rw [es,em,ew,Nat.mul_comm p w,←Nat.mul_assoc,Nat.mul_right_comm (g*w) p s,Nat.mul_div_cancel _ pos,Nat.mul_assoc]
  have inv : Per (heads (p^k*p) N a) (P/p) := step.symm ▸ mulPer hg (w*s)
  intro i il
  have u := (hits (N:=N) (n:=p^k*p) (a i) a).mpr ⟨i,il,rfl⟩
  rw [←inv] at u
  obtain ⟨j,jl,v⟩ := (hits _ _).mp u
  refine ⟨j,jl,?_⟩
  intro t
  rw [Nat.add_comm (P/p),←modPer bp (t+(a i+P/p)),←modPer bp (t+a j),
     Nat.add_mod t (a i+P/p),←v,←Nat.add_mod]
end Gray06F
