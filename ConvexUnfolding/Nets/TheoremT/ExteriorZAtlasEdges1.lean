module

public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_00
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_01
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_02
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_03
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_04
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_05
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_06
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_07
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_08
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges1_09

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All edge checks on exterior placement 1
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem edgeCheck_sheet_1 (z : Nat) (hhi : z<2697) : edgeCheck 1 z=true := by
  by_cases h0 : z<155
  · exact edgeCheck_block_1_0 z (by omega) h0
  by_cases h1 : z<228
  · exact edgeCheck_block_1_1 z (by omega) h1
  by_cases h2 : z<270
  · exact edgeCheck_block_1_2 z (by omega) h2
  by_cases h3 : z<337
  · exact edgeCheck_block_1_3 z (by omega) h3
  by_cases h4 : z<358
  · exact edgeCheck_block_1_4 z (by omega) h4
  by_cases h5 : z<1073
  · exact edgeCheck_block_1_5 z (by omega) h5
  by_cases h6 : z<1111
  · exact edgeCheck_block_1_6 z (by omega) h6
  by_cases h7 : z<1166
  · exact edgeCheck_block_1_7 z (by omega) h7
  by_cases h8 : z<1916
  · exact edgeCheck_block_1_8 z (by omega) h8
  exact edgeCheck_block_1_9 z (by omega) hhi

#print axioms edgeCheck_sheet_1
end ConvexUnfolding.SectionK.ExteriorAtlas
