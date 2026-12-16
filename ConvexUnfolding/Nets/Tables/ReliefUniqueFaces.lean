module
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace00
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace01
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace02
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace03
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace04
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace05
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace06
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace07
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace08
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace09
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace10
public import ConvexUnfolding.Nets.Tables.ReliefUniqueFace11
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All representative affine responses
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
theorem representative_faces (i : Nat) (hi : i<faceClassCount) : repFaceCheck i=true := by
  change i<1086 at hi
  by_cases split576 : i<576
  ·
    by_cases split288 : i<288
    ·
      by_cases split96 : i<96
      ·
        exact representative_faces_0 i (by omega) (by omega)
      ·
        by_cases split192 : i<192
        ·
          exact representative_faces_96 i (by omega) (by omega)
        ·
          exact representative_faces_192 i (by omega) (by omega)
    ·
      by_cases split384 : i<384
      ·
        exact representative_faces_288 i (by omega) (by omega)
      ·
        by_cases split480 : i<480
        ·
          exact representative_faces_384 i (by omega) (by omega)
        ·
          exact representative_faces_480 i (by omega) (by omega)
  ·
    by_cases split864 : i<864
    ·
      by_cases split672 : i<672
      ·
        exact representative_faces_576 i (by omega) (by omega)
      ·
        by_cases split768 : i<768
        ·
          exact representative_faces_672 i (by omega) (by omega)
        ·
          exact representative_faces_768 i (by omega) (by omega)
    ·
      by_cases split960 : i<960
      ·
        exact representative_faces_864 i (by omega) (by omega)
      ·
        by_cases split1056 : i<1056
        ·
          exact representative_faces_960 i (by omega) (by omega)
        ·
          exact representative_faces_1056 i (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
