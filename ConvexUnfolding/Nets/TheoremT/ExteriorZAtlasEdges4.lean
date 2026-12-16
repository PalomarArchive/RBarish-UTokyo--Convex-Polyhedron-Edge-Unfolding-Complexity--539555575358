module

public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4_00
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4_01
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4_02
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4_03
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4_04
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4_05
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4_06
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4_07
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges4_08

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All edge checks on exterior placement 4
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem edgeCheck_sheet_4 (z : Nat) (hhi : z<2697) : edgeCheck 4 z=true := by
  by_cases h0 : z<174
  · exact edgeCheck_block_4_0 z (by omega) h0
  by_cases h1 : z<239
  · exact edgeCheck_block_4_1 z (by omega) h1
  by_cases h2 : z<282
  · exact edgeCheck_block_4_2 z (by omega) h2
  by_cases h3 : z<301
  · exact edgeCheck_block_4_3 z (by omega) h3
  by_cases h4 : z<377
  · exact edgeCheck_block_4_4 z (by omega) h4
  by_cases h5 : z<1097
  · exact edgeCheck_block_4_5 z (by omega) h5
  by_cases h6 : z<1177
  · exact edgeCheck_block_4_6 z (by omega) h6
  by_cases h7 : z<2336
  · exact edgeCheck_block_4_7 z (by omega) h7
  exact edgeCheck_block_4_8 z (by omega) hhi

#print axioms edgeCheck_sheet_4
end ConvexUnfolding.SectionK.ExteriorAtlas
