import Foundation
namespace Polygon
abbrev Word := Nat × Nat × Nat × Nat
def start : Word := (0,1,2,3)
def exchange (v : Word) (i : Nat) : Word :=
  match v,i with
  | (a,b,c,d),1 => (b,a,c,d)
  | (a,b,c,d),2 => (c,b,a,d)
  | (a,b,c,d),3 => (d,b,c,a)
  | v,_ => v
def trace (v : Word) : List Nat → List Word
  | [] => [v]
  | i::w => v :: trace (exchange v i) w
def pairs (a b : Word) : List Word → Bool
  | x::y::t => (x == a && y == b) || (x == b && y == a) || pairs a b t
  | _ => false
def support (p : List Word) : List Word → Bool
  | [] => true
  | a::b::t => pairs a b p && support p t
  | _ => false
def check (endpoint : Word) (len : Nat) (path polygon : List Nat) : Bool :=
  let p := trace start path
  let q := trace start polygon
  (path ++ polygon).all (fun i => 1 ≤ i && i ≤ 3) &&
    p.length == 24 && p.getLast? == some endpoint && decide p.Nodup &&
    polygon.length == len && q.getLast? == some start && decide q.dropLast.Nodup &&
    support p q.dropLast
set_option maxRecDepth 5000
theorem table :
    check (0, 1, 3, 2) 6 [1, 2, 1, 2, 1, 3, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 3] [1, 2, 1, 2, 1, 2] = true ∧
    check (0, 1, 3, 2) 8 [1, 2, 1, 2, 1, 3, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 3] [1, 2, 1, 3, 1, 2, 1, 3] = true ∧
    check (1, 0, 2, 3) 6 [2, 1, 2, 3, 1, 2, 1, 2, 1, 3, 2, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1, 3, 2] [2, 1, 2, 1, 2, 1] = true ∧
    check (1, 0, 2, 3) 8 [2, 1, 2, 1, 3, 2, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1, 3, 2, 1, 2, 1, 2, 3] [2, 1, 2, 3, 2, 1, 2, 3] = true ∧
    check (1, 2, 3, 0) 6 [1, 2, 1, 2, 1, 3, 1, 3, 1, 2, 1, 2, 1, 3, 1, 2, 3, 1, 2, 1, 3, 1, 2] [1, 2, 1, 2, 1, 2] = true ∧
    check (1, 2, 3, 0) 8 [1, 2, 1, 2, 1, 3, 1, 3, 1, 2, 1, 2, 1, 3, 1, 2, 3, 1, 2, 1, 3, 1, 2] [1, 3, 1, 2, 1, 3, 1, 2] = true := by decide +kernel
#print axioms table
end Polygon
