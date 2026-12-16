module

public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges2_00
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges2_01
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges2_02
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges2_03
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges2_04
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges2_05
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges2_06

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All edge checks on exterior placement 2
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem edgeCheck_sheet_2 (z : Nat) (hhi : z<2697) : edgeCheck 2 z=true := by
  by_cases h0 : z<217
  · exact edgeCheck_block_2_0 z (by omega) h0
  by_cases h1 : z<268
  · exact edgeCheck_block_2_1 z (by omega) h1
  by_cases h2 : z<361
  · exact edgeCheck_block_2_2 z (by omega) h2
  by_cases h3 : z<1102
  · exact edgeCheck_block_2_3 z (by omega) h3
  by_cases h4 : z<1178
  · exact edgeCheck_block_2_4 z (by omega) h4
  by_cases h5 : z<2501
  · exact edgeCheck_block_2_5 z (by omega) h5
  exact edgeCheck_block_2_6 z (by omega) hhi

#print axioms edgeCheck_sheet_2
end ConvexUnfolding.SectionK.ExteriorAtlas
