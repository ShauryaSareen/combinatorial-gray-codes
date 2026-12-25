import PivotClose
/-! n=5, treated separately: the pivot formulas need n≥7. Direct finite certificates. -/
namespace Opus02
open DD CycleCert Chunk Check
theorem five_one : BandCycle (n:=5) (by decide) 1 :=
  cycleCert (S:=[1,3,7,15,11,5]) (m:=2147483646) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
theorem five_two : BandCycle (n:=5) (by decide) 2 :=
  cycleCert (S:=[3,7,5,11]) (m:=394165992) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- every odd n≥5; r=2 is the middle band at n=5 -/
theorem two_widest {n : Nat} (hn : 0<n) (n5 : 5≤n) (odd : n%2=1) : BandCycle hn 1 ∧ BandCycle hn 2 := by
  by_cases h : n=5
  · subst h;exact ⟨five_one,five_two⟩
  exact ⟨band_one hn (by omega) odd,band_two hn (by omega) odd⟩
end Opus02
