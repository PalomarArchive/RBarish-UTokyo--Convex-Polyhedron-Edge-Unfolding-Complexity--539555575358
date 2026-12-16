module

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The three fixed boundary faces of the source patch
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces

def boundaryFace (N k : Nat) := if k=0 then 0 else if k=1 then 1 else 2*N

theorem boundary_face_le (N k : Nat) (hn : 0<N) : boundaryFace N k≤2*N := by
  unfold boundaryFace
  split
  · exact Nat.zero_le _
  · split
    · omega
    · exact Nat.le_refl _

end ConvexUnfolding.SectionK.MixedFaces
