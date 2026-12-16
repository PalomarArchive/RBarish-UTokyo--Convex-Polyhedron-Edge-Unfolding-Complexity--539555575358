module

public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges5_00
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges5_01
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges5_02
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges5_03
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges5_04
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges5_05
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges5_06

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All edge checks on exterior placement 5
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem edgeCheck_sheet_5 (z : Nat) (hhi : z<2697) : edgeCheck 5 z=true := by
  by_cases h0 : z<169
  · exact edgeCheck_block_5_0 z (by omega) h0
  by_cases h1 : z<289
  · exact edgeCheck_block_5_1 z (by omega) h1
  by_cases h2 : z<558
  · exact edgeCheck_block_5_2 z (by omega) h2
  by_cases h3 : z<1101
  · exact edgeCheck_block_5_3 z (by omega) h3
  by_cases h4 : z<1178
  · exact edgeCheck_block_5_4 z (by omega) h4
  by_cases h5 : z<2540
  · exact edgeCheck_block_5_5 z (by omega) h5
  exact edgeCheck_block_5_6 z (by omega) hhi

#print axioms edgeCheck_sheet_5
end ConvexUnfolding.SectionK.ExteriorAtlas
