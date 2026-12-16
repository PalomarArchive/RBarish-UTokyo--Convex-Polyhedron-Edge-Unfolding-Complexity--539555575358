module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 1, edges 0 through 154
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_0 : partCheck (edgeCheck 1) 0 81=true :=
  grouped_part 1 0 81 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_81 : partCheck (edgeCheck 1) 81 5=true :=
  grouped_part 1 81 5 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_86 : partCheck (edgeCheck 1) 86 6=true :=
  grouped_part 1 86 6 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_92 : partCheck (edgeCheck 1) 92 11=true :=
  grouped_part 1 92 11 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_103 : partCheck (edgeCheck 1) 103 44=true :=
  grouped_part 1 103 44 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_147 : partCheck (edgeCheck 1) 147 3=true :=
  grouped_part 1 147 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_150 : partCheck (edgeCheck 1) 150 2=true :=
  grouped_part 1 150 2 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_1_152 : partCheck (edgeCheck 1) 152 3=true :=
  grouped_part 1 152 3 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_1_0 (z : Nat) (hlo : 0≤z) (hhi : z<155) : edgeCheck 1 z=true := by
  by_cases h0 : z<81
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_0 z (by omega) h0
  by_cases h1 : z<86
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_81 z (by omega) h1
  by_cases h2 : z<92
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_86 z (by omega) h2
  by_cases h3 : z<103
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_92 z (by omega) h3
  by_cases h4 : z<147
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_103 z (by omega) h4
  by_cases h5 : z<150
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_147 z (by omega) h5
  by_cases h6 : z<152
  · exact partCheck_at _ _ _ edgeCheck_chunk_1_150 z (by omega) h6
  exact partCheck_at _ _ _ edgeCheck_chunk_1_152 z (by omega) hhi

#print axioms edgeCheck_block_1_0
end ConvexUnfolding.SectionK.ExteriorAtlas
