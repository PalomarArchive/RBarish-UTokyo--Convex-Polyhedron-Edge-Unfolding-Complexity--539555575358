module

public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges2
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges3
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges5
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges6

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All seven exterior edge-placement checks
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem edgeCheck_all (j : Fin 7) (z : Nat) (hz : z<2697) : edgeCheck j.val z=true := by
  by_cases h0 : j.val=0
  · rw [h0]; exact edgeCheck_sheet_0 _ hz
  by_cases h1 : j.val=1
  · rw [h1]; exact edgeCheck_sheet_1 _ hz
  by_cases h2 : j.val=2
  · rw [h2]; exact edgeCheck_sheet_2 _ hz
  by_cases h3 : j.val=3
  · rw [h3]; exact edgeCheck_sheet_3 _ hz
  by_cases h4 : j.val=4
  · rw [h4]; exact edgeCheck_sheet_4 _ hz
  by_cases h5 : j.val=5
  · rw [h5]; exact edgeCheck_sheet_5 _ hz
  rw [show j.val=6 by omega]; exact edgeCheck_sheet_6 _ hz

#print axioms edgeCheck_all
end ConvexUnfolding.SectionK.ExteriorAtlas
