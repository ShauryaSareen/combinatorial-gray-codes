import OddCycle
namespace Literal
open DD Eight Eight.Halves
variable {A : Type} {s : List A}

theorem noFour {R : A → A → Prop} {B : Type} (g : A → B)
    (h : ∀ x y, g x = g y → R x y)
    (p : ∀ a b c d : B, a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d)
    (t : Transversal (·∈s) R) (u : s.Nodup) : s.length≤3 := by
  match s with
  | [] | [_] | [_,_] | [_,_,_] => simp
  | a::b::c::d::l =>
    have j := t.2
    simp only [List.nodup_cons,List.mem_cons,not_or] at u
    rcases p (g a) (g b) (g c) (g d) with k|k|k|k|k|k
    all_goals
      have Y := j _ _ (by first | exact List.mem_cons_self | simp) (by simp) (h _ _ k)
      grind

theorem noThree {R : A → A → Prop} (g : A → Bool)
    (h : ∀ x y, g x = g y → R x y)
    (t : Transversal (·∈s) R) (u : s.Nodup) : s.length≤2 := by
  match s with
  | [] | [_] | [_,_] => simp
  | a::b::c::l =>
    have p : g a=g b ∨ g a=g c ∨ g b=g c := by
      cases g a <;> cases g b <;> cases g c <;> decide
    have j := t.2
    simp only [List.nodup_cons,List.mem_cons,not_or] at u
    rcases p with k|k|k
    all_goals
      have Y := j _ _ (by first | exact List.mem_cons_self | simp) (by simp) (h _ _ k)
      grind

def mark (x : Bool × Bool × Bool) : Option Bool :=
  if x.1=x.2.1 then some (xor x.1 x.2.2) else none

theorem smallOdd {s : List (cube 1).W} (t : Transversal (·∈s) (RC (cube 1)))
    (u : s.Nodup) : s.length≤3 := by
  apply noFour mark _ _ t u
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp [mark,RC,Eight.R,cube,grow,atom]
  rintro (_|(_|_)) (_|(_|_)) (_|(_|_)) (_|(_|_)) <;> decide


def fullCycle (q : Instance) :=
  ∃ s u v, 3≤List.length s ∧ s.Nodup ∧ Transversal (·∈s) q.rel ∧
    Route q.edge u s v ∧ q.edge v u

theorem isFull {P Q : Instance} (e : Iso P Q) (c : fullCycle P) : fullCycle Q := by
  obtain ⟨s,u,v,l,d,t,a,b⟩ := c
  exact ⟨s.map e.f,_,_,by simpa using l,e.nodup d,e.trans t,e.route a,(e.adj _ _).mp b⟩

theorem fromWalk {E : A → A → Prop} {u v : A} (x : s.head?=some u) (y : s.getLast?=some v)
    (w : Walk E s) : Route E u s v := by
  induction s generalizing u with
  | nil => simp at x
  | cons a l ih =>
    simp at x
    subst u
    cases l with
    | nil => simp at y;subst v;exact .one _
    | cons b l =>
      have t : (b::l).getLast?=some v := by simpa using y
      exact (Route.one a).join (w a b [] l rfl)
        (ih (u:=b) rfl t (fun x y p q h => w x y (a::p) q (by simp [h])))

theorem smallBound (n : Nat) (h : n≤3) (pos : 0<n) (c : Cycle n one) : False := by
  obtain ⟨e⟩ := transport n pos
  obtain ⟨s,l,d,t,x,y,u,v,w,a⟩ := c
  have j := isFull e ⟨s,x,y,l,d,t,fromWalk u v w,a⟩
  clear e s l d t x y u v w a
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl
  · obtain ⟨s,_,_,l,d,t,_⟩ := j
    have y := noThree (R:=RC atom) id (fun _ _ a => .inl (.inl a)) t d
    omega
  · obtain ⟨s,_,_,l,d,t,_⟩ := j
    have y := noThree (R:=Halves.equiv (!·)) (fun z => xor z.1 z.2) (by
      rintro ⟨a,b⟩ ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp [Halves.equiv,neg]) t d
    omega
  obtain ⟨s,u,v,l,d,t,w,a⟩ := j
  have y := smallOdd t d
  have q := good 1
  have b := (colours (E:=(cube 1).step) w (cube 1).colour q.change).mpr
    (by have g := q.change _ _ a;rw [← g];simp)
  omega

theorem cyclicClassification (n : Nat) (pos : 0<n) :
    Cycle n one ↔ 5≤n ∧ n%4≠0 := by
  refine ⟨fun c => ?_,fun h => allPositive n h.1 h.2⟩
  have u : n%4≠0 := by
    obtain ⟨s,_,d,t,_,_,_,_,w,_⟩ := c
    exact (neckties n pos).mp ⟨s,d,w,t⟩
  have v : ¬ n≤3 := fun a => smallBound n a pos c
  omega
end Literal
