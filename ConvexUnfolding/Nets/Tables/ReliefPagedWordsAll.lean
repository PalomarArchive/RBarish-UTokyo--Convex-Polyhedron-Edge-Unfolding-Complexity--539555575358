module
public import ConvexUnfolding.Nets.Tables.ReliefPagedWordsBlock000
public import ConvexUnfolding.Nets.Tables.ReliefPagedWordsBlock001
public import ConvexUnfolding.Nets.Tables.ReliefPagedWordsBlock002
public import ConvexUnfolding.Nets.Tables.ReliefPagedWordsBlock003
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefpagedwords_valid (a : Nat) (h : a<1180) : geometryWordCheck a=true := by
  by_cases s640 : a<640
  ·
    by_cases s320 : a<320
    ·
      exact checkRegionReliefPagedWords0 a (by omega) (by omega)
    ·
      exact checkRegionReliefPagedWords1 a (by omega) (by omega)
  ·
    by_cases s960 : a<960
    ·
      exact checkRegionReliefPagedWords2 a (by omega) (by omega)
    ·
      exact checkRegionReliefPagedWords3 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
