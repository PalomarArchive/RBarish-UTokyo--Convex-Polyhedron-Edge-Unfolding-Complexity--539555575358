module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes01

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 28096 through 28159
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨286,15,10,3,2,3⟩,.lattice Bases.extraAxes3 [0,1,2,3,4,5,6,7,8,9,10,11,12] 9),
  (⟨286,14,10,3,2,3⟩,.lattice Bases.extraAxes3 [0,1,2,3,4,5,6,7,8,9,10,11,12] 9),
  (⟨286,11,10,3,2,2⟩,.lattice Bases.extraAxes16 [0,1,2,3,4,5,6,7,8] 5),
  (⟨286,12,10,3,2,2⟩,.lattice Bases.extraAxes16 [0,1,2,3,4,5,6,7,8] 5),
  (⟨286,14,10,3,2,2⟩,.lattice Bases.extraAxes16 [0,1,2,3,4,5,6,7,8] 5),
  (⟨286,15,10,3,2,2⟩,.lattice Bases.extraAxes16 [0,1,2,3,4,5,6,7,8] 5)]
private def g1 : List (RowSpec × Method) := [
  (⟨410,11,13,3,2,3⟩,.distance 4 72772550322134052057294737296182630930639675400989884531203029172628267254993726214813476038928299034146580011261135129100522321),
  (⟨410,12,13,3,2,3⟩,.distance 4 72772550322134052057294737296182630930639675400989884531203029172628267254993726214813476038928299034146580011261135129100522321),
  (⟨410,14,10,3,2,3⟩,.distance 4 72772550322134052057294737296182630930639675400989884531203029172628267254993726214813476038928299034146580011261135129100522321),
  (⟨410,15,10,3,2,3⟩,.distance 4 72772550322134052057294737296182630930639675400989884531203029172628267254993726214813476038928299034146580011261135129100522321),
  (⟨410,14,10,3,3,3⟩,.modular []),
  (⟨410,15,10,3,3,3⟩,.modular []),
  (⟨410,14,13,3,3,3⟩,.modular []),
  (⟨410,15,13,3,3,3⟩,.modular []),
  (⟨410,11,13,3,3,3⟩,.modular []),
  (⟨410,12,13,3,3,3⟩,.modular [])]
private def g2 : List (RowSpec × Method) := [
  (⟨348,11,13,3,2,2⟩,.lattice Bases.extraAxes13 [4,0,3,1,2,5,6,7,8] 4),
  (⟨348,12,13,3,2,2⟩,.lattice Bases.extraAxes13 [4,0,3,1,2,5,6,7,8] 4),
  (⟨348,11,10,3,2,2⟩,.lattice Bases.extraAxes13 [4,0,3,1,2,5,6,7,8] 4),
  (⟨348,12,10,3,2,2⟩,.lattice Bases.extraAxes13 [4,0,3,1,2,5,6,7,8] 4),
  (⟨348,14,10,3,2,2⟩,.lattice Bases.extraAxes13 [4,0,3,1,2,5,6,7,8] 4),
  (⟨348,15,10,3,2,2⟩,.lattice Bases.extraAxes13 [4,0,3,1,2,5,6,7,8] 4)]
private def g3 : List (RowSpec × Method) := [
  (⟨348,11,13,3,2,3⟩,.lattice Bases.extraAxes6 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨348,12,13,3,2,3⟩,.lattice Bases.extraAxes6 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨348,14,10,3,2,3⟩,.lattice Bases.extraAxes6 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨348,15,10,3,2,3⟩,.lattice Bases.extraAxes6 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4)]
private def g4 : List (RowSpec × Method) := [
  (⟨348,11,13,3,6,6⟩,.distance 4 2439144006089286906105469186070914545308243),
  (⟨348,12,13,3,6,6⟩,.distance 4 2439144006089286906105469186070914545308243),
  (⟨348,14,13,3,6,6⟩,.distance 4 2439144006089286906105469186070914545308243),
  (⟨348,15,13,3,6,6⟩,.distance 4 2439144006089286906105469186070914545308243),
  (⟨348,14,13,3,3,3⟩,.modular [])]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 28096 64 17512308133302764344401207982690879183076944169826214888247091578687676806278887948953548589028090091370410609737792 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p3 : rowsOK g3=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p4 : rowsOK g4=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 (rowsOK_append _ _ p2 (rowsOK_append _ _ p3 p4))))

theorem part439 (i : Nat) (lo : 28096≤i) (hi : i<28160) : CachedGap i :=
  block_sound 28096 64 17512308133302764344401207982690879183076944169826214888247091578687676806278887948953548589028090091370410609737792 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
