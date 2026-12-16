module

public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges3_00
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges3_01
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges3_02
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges3_03
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges3_04
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges3_05
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges3_06

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All edge checks on exterior placement 3
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem edgeCheck_sheet_3 (z : Nat) (hhi : z<2697) : edgeCheck 3 z=true := by
  by_cases h0 : z<203
  · exact edgeCheck_block_3_0 z (by omega) h0
  by_cases h1 : z<271
  · exact edgeCheck_block_3_1 z (by omega) h1
  by_cases h2 : z<300
  · exact edgeCheck_block_3_2 z (by omega) h2
  by_cases h3 : z<760
  · exact edgeCheck_block_3_3 z (by omega) h3
  by_cases h4 : z<1122
  · exact edgeCheck_block_3_4 z (by omega) h4
  by_cases h5 : z<1701
  · exact edgeCheck_block_3_5 z (by omega) h5
  exact edgeCheck_block_3_6 z (by omega) hhi

#print axioms edgeCheck_sheet_3
end ConvexUnfolding.SectionK.ExteriorAtlas
