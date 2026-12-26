import Foundation
namespace Four
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
/- Slots center,1,2,3 are written out individually. A visited set is stored
as a bitset indexed by the four base-4 digits. Each recursive call spends one
unit of the corresponding remaining leaf budget. -/
def go : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
| 0,x,a,b,c,_,_,_,_ => x == 0 && a == 1 && b == 2 && c == 3
| t+1,x,a,b,c,i,j,k,S =>
  let u := x+4*a+16*b+64*c
  let V := S + (1 <<< u)
  if (S >>> u) % 2 == 1 then false else
  ((i != 0) && go t a x b c (i-1) j k V) ||
  ((j != 0) && go t b a x c i (j-1) k V) ||
  ((k != 0) && go t c a b x i j (k-1) V)
/- Root 0123, forced first two distinct swaps normalized to 1 then 2.
The two visited indices are 228 and 225. After 1,2 the slots are 2013. -/
theorem none12 : go 22 2 0 1 3 7 7 8 ((1 <<< 228) + (1 <<< 225)) = false := by
  decide +kernel
#print axioms none12
end Four
