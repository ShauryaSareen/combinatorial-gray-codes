import Init
namespace Ex.Code

theorem startD {i j : Nat} (hi : i<262116) (p : i%809=j%809) (r : i%2=j%2) :
    (131058+j+(262116-i))%809=0 ∧ (131058+j+(262116-i))%2=0 := by
  constructor
  · clear r
    omega
  · clear p
    omega

theorem finishD {i j t : Nat} (hi : i<262116) (d : (131058+j+(262116-i))%87372=0) :
    (t+i)%87372=(t+131058+j)%87372 := by
  have e : t+i+(131058+j+(262116-i))=t+131058+j+262116 := by omega
  have r := congrArg (fun n => n%87372) e
  dsimp only at r
  rw [Nat.add_mod,d,Nat.add_zero,Nat.mod_mod,Nat.add_mod (t+131058+j),
    show 262116%87372=0 by decide,Nat.add_zero,Nat.mod_mod] at r
  exact r

theorem finishH {i j t : Nat} (z : (t+i)%262116=(t+131058+j)%262116) :
    (i+131058)%262116=j%262116 := by omega
