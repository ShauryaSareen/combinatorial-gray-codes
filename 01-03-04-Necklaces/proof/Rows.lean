import Words
open DD Flux
namespace BandFlow
noncomputable section
open Classical
variable {n r D : Nat} {hn : 0<n} {x y : Word n} {w : Nat → Nat} {A B : List (Word n)}
def adjMass (hn : 0<n) (w : Nat → Nat) (x y : Word n) :=
  (hits hn x y).length * w (min (weight x) (weight y))

def pick (hn : 0<n) (w : Nat → Nat) (x y : Word n) (i : Fin n) : Int :=
  if rep hn (changeBit x i)=rep hn y then (w (min (weight x) (weight y)):Int) else 0

theorem mass_eq (hn : 0<n) (w : Nat → Nat) (x y : Word n) :
    (adjMass hn w x y:Int) = Flux.total (pick hn w x y) (List.finRange n) := by
  let p (i : Fin n) := decide (rep hn (changeBit x i)=rep hn y)
  suffices ∀ l : List (Fin n),
      (((l.filter p).length*w (min (weight x) (weight y)):Nat):Int) =
        Flux.total (pick hn w x y) l from this _
  intro l
  induction l with
  | nil => simp [Flux.total]
  | cons i l ih =>
    rw [Flux.total,←ih,List.filter_cons]
    by_cases h : rep hn (changeBit x i)=rep hn y
    · simp [p,h,pick,Nat.add_mul,Int.add_comm]
    simp [p,h,pick]

def unit (w : Nat → Nat) (x : Word n) (i : Fin n) : Int :=
  if x i then (w (weight x-1):Int) else (w (weight x):Int)

theorem unit_eq (w : Nat → Nat) (x : Word n) (i : Fin n) :
    (w (min (weight x) (weight (changeBit x i))):Int)=unit w x i := by
  have g := changeWeight x i
  unfold unit
  cases h : x i
  · rw [if_neg (by decide),show min (weight x) (weight (changeBit x i))=weight x by
      have := g.2 h;omega]
  · rw [if_pos rfl,show min (weight x) (weight (changeBit x i))=weight x-1 by
      have := g.1 h;omega]

theorem unitTotal (s : Radial n r D w) (bx : band r x) :
    Flux.total (unit w x) (List.finRange n) = D := by
  have aux (l : List (Fin n)) : Flux.total (unit w x) l =
      (((l.length-(l.filter x).length)*w (weight x) + (l.filter x).length*w (weight x-1):Nat):Int) := by
    induction l with
    | nil => simp [Flux.total]
    | cons a l ih =>
      have le := List.length_filter_le x l
      rw [Flux.total,ih,List.filter_cons,List.length_cons]
      cases h : x a
      · simp only [unit,h,Bool.false_eq_true,if_false,show l.length+1-(l.filter x).length=
          (l.length-(l.filter x).length)+1 by omega,Nat.add_mul]
        simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.one_mul]
        omega
      · simp only [unit,h,if_true,List.length_cons,Nat.add_sub_add_right,Nat.add_mul]
        simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.one_mul]
        omega
  rw [aux,List.length_finRange]
  exact congrArg (fun z : Nat => (z:Int)) (s.degree _ bx.1 bx.2)

theorem onlyOne {U T : Type} (f : U → T) {l : List U} (nd : (l.map f).Nodup)
    (u : T) (k : Int) :
    Flux.total (fun a => if u=f a then k else 0) l =
      if u ∈ l.map f then k else 0 := by
  induction l with
  | nil => simp [Flux.total]
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [Flux.total,ih nd.2]
    by_cases h : u=f a
    · subst u;simp [nd.1]
    simp [h]

theorem row (s : Radial n r D w) (bx : band r x)
    (nd : (B.map (rep hn)).Nodup)
    (complete : ∀ i, band r (changeBit x i) → rep hn (changeBit x i)∈B.map (rep hn)) :
    Flux.total (fun y => (adjMass hn w x y:Int)) B = D := by
  simp only [mass_eq]
  rw [totalSwap B (List.finRange n) (pick hn w x),←unitTotal s bx]
  apply total_eq
  intro i _
  have h := onlyOne (rep hn) nd (rep hn (changeBit x i)) (unit w x i)
  rw [total_eq _ (fun y => if rep hn (changeBit x i)=rep hn y then unit w x i else 0) B
    (by intro y _;simp only [pick];split
        · next e => rw [←wt_eq e,unit_eq]
        · rfl),h]
  split
  · rfl
  next m =>
    have out : ¬band r (changeBit x i) := fun b => m (complete i b)
    rw [←unit_eq]
    have z : w (min (weight x) (weight (changeBit x i)))=0 := by
      apply Nat.eq_zero_of_not_pos;intro p
      have l := (s.support _).mp p
      have k := changeWeight x i
      unfold band at out bx
      cases t : x i
      · have := k.2 t;omega
      · have := k.1 t;omega
    simp [z]


theorem wt_step (e : OrbAdj hn x y) :
    weight x+1=weight y ∨ weight y+1=weight x := by
  obtain ⟨d,h⟩ := align e 0
  rw [rot_nil] at h
  obtain ⟨i,q⟩ := bitRecover ((Check.oneEdge n).2 h)
  have g := changeWeight x i
  rw [q,wt_rot] at g
  cases t : x i
  · exact .inl (g.2 t)
  · exact .inr (g.1 t)

theorem mass_pos (s : Radial n r D w) (bx : band r x) (by' : band r y) :
    0<adjMass hn w x y ↔ OrbAdj hn x y := by
  unfold adjMass
  constructor
  · intro p;exact hitEdge.mp (Nat.pos_of_mul_pos_right p)
  intro e
  apply Nat.mul_pos (hitEdge.mpr e)
  apply (s.support _).mpr
  have := wt_step e
  unfold band at bx by'
  omega

theorem bandMatrix (s : Radial n r D w) (sp : Spans hn r (A++B))
    (free : ∀ a, band r a → Free hn a)
    (parA : ∀ a ∈ A, weight a%2=0) (parB : ∀ b ∈ B, weight b%2=1) :
    (∀ a ∈ A, Flux.total (fun b => (adjMass hn w a b:Int)) B=D) ∧
    (∀ b ∈ B, Flux.total (fun a => (adjMass hn w a b:Int)) A=D) ∧
    (∀ a ∈ A, ∀ b ∈ B, 2*adjMass hn w a b ≤ D) ∧
    (∀ a ∈ A, ∀ b ∈ B, 0<adjMass hn w a b ↔ OrbAdj hn a b) := by
  have l (a : Word n) (m : a∈A) := sp.2.1 a (by simp [m])
  have u (b : Word n) (m : b∈B) := sp.2.1 b (by simp [m])
  have h := sp.1
  rw [List.map_append,List.nodup_append] at h
  have both (x : Word n) (i : Fin n) (z : band r (changeBit x i)) :
      rep hn (changeBit x i) ∈ A.map (rep hn) ∨ rep hn (changeBit x i) ∈ B.map (rep hn) := by
    simpa only [List.map_append,List.mem_append] using sp.2.2 _ z
  have other (x : Word n) (i : Fin n) (y : Word n)
      (e : rep hn y = rep hn (changeBit x i)) : weight x%2 ≠ weight y%2 := by
    rw [wt_eq e]
    have v := changeWeight x i
    cases t : x i
    · have := v.2 t;omega
    · have := v.1 t;omega
  refine ⟨?_,?_,?_,fun a m b k => mass_pos s (l a m) (u b k)⟩
  · intro a m
    apply row s (l a m) h.2.1
    intro i z
    apply (both a i z).resolve_left
    intro q
    obtain ⟨v,j,g⟩ := List.mem_map.mp q
    exact other _ _ _ g ((parA _ m).trans (parA _ j).symm)
  · intro b m
    rw [total_eq _ (fun a => (adjMass hn w b a:Int)) A (by
      intro a ma;unfold adjMass
      rw [hitSym (free _ (l _ ma)) (free _ (u _ m)),Nat.min_comm])]
    apply row s (u b m) h.1
    intro i z
    apply (both b i z).resolve_right
    intro q
    obtain ⟨v,j,g⟩ := List.mem_map.mp q
    exact other _ _ _ g ((parB _ m).trans (parB _ j).symm)
  · intro a m b _
    have q := hitCap (y:=b) (free _ (l a m))
    unfold adjMass
    rw [←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2*(hits hn a b).length ≤4 by omega)) (s.cap _)

end
end BandFlow
