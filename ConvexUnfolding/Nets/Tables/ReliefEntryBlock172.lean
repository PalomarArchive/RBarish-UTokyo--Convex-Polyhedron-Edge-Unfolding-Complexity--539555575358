module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix00
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix08
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix10

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 11008 through 11071
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨808,35,25,6,5,5⟩,.distance 4 1713709413064079808762532977134984824949356685836284300408529915977481172264793970583331269806400266296655876691),
  (⟨808,36,25,6,5,5⟩,.distance 4 1713709413064079808762532977134984824949356685836284300408529915977481172264793970583331269806400266296655876691),
  (⟨808,38,34,6,5,5⟩,.distance 4 1713709413064079808762532977134984824949356685836284300408529915977481172264793970583331269806400266296655876691),
  (⟨808,39,34,6,5,5⟩,.distance 4 1713709413064079808762532977134984824949356685836284300408529915977481172264793970583331269806400266296655876691),
  (⟨808,474,34,6,5,5⟩,.distance 4 1713709413064079808762532977134984824949356685836284300408529915977481172264793970583331269806400266296655876691),
  (⟨808,475,34,6,5,5⟩,.distance 4 1713709413064079808762532977134984824949356685836284300408529915977481172264793970583331269806400266296655876691),
  (⟨808,26,34,6,5,5⟩,.distance 4 1713709413064079808762532977134984824949356685836284300408529915977481172264793970583331269806400266296655876691),
  (⟨808,27,34,6,5,5⟩,.distance 4 1713709413064079808762532977134984824949356685836284300408529915977481172264793970583331269806400266296655876691)]
private def g1 : List (RowSpec × Method) := [
  (⟨623,26,37,6,4,5⟩,.lattice Bases.axes8 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨623,27,37,6,4,5⟩,.lattice Bases.axes8 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨623,26,34,6,4,5⟩,.lattice Bases.axes8 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨623,27,34,6,4,5⟩,.lattice Bases.axes8 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨623,38,25,6,4,5⟩,.lattice Bases.axes8 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨623,39,25,6,4,5⟩,.lattice Bases.axes8 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨623,35,25,6,4,5⟩,.lattice Bases.axes8 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨623,36,25,6,4,5⟩,.lattice Bases.axes8 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10)]
private def g2 : List (RowSpec × Method) := [
  (⟨623,26,37,6,4,4⟩,.distance 6 134554981694088729107487099555221201379608974180983857754577779760181390816706165741201196980694158955845),
  (⟨623,27,37,6,4,4⟩,.lattice Bases.extraAxes12 [3,0,1,2,4,5,6,7,8] 6),
  (⟨623,26,473,6,4,4⟩,.distance 6 134554981694088729107487099555221201379608974180983857754577779760181390816706165741201196980694158955845),
  (⟨623,27,473,6,4,4⟩,.lattice Bases.extraAxes12 [3,0,1,2,4,5,6,7,8] 6),
  (⟨623,26,25,6,4,4⟩,.distance 6 134554981694088729107487099555221201379608974180983857754577779760181390816706165741201196980694158955845),
  (⟨623,27,25,6,4,4⟩,.lattice Bases.extraAxes12 [3,0,1,2,4,5,6,7,8] 6),
  (⟨623,38,25,6,4,4⟩,.distance 6 134554981694088729107487099555221201379608974180983857754577779760181390816706165741201196980694158955845),
  (⟨623,39,25,6,4,4⟩,.lattice Bases.extraAxes12 [3,0,1,2,4,5,6,7,8] 6),
  (⟨623,474,25,6,4,4⟩,.distance 6 134554981694088729107487099555221201379608974180983857754577779760181390816706165741201196980694158955845),
  (⟨623,475,25,6,4,4⟩,.lattice Bases.extraAxes12 [3,0,1,2,4,5,6,7,8] 6)]
private def g3 : List (RowSpec × Method) := [
  (⟨624,26,34,6,4,5⟩,.lattice Bases.axes143 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨624,27,34,6,4,5⟩,.lattice Bases.axes143 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨624,26,37,6,4,5⟩,.lattice Bases.axes143 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨624,27,37,6,4,5⟩,.lattice Bases.axes143 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨624,35,25,6,4,5⟩,.lattice Bases.axes143 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨624,36,25,6,4,5⟩,.lattice Bases.axes143 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨624,38,25,6,4,5⟩,.lattice Bases.axes143 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨624,39,25,6,4,5⟩,.lattice Bases.axes143 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10)]
private def g4 : List (RowSpec × Method) := [
  (⟨625,26,37,6,4,5⟩,.lattice Bases.axes169 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨625,27,37,6,4,5⟩,.lattice Bases.axes169 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨625,26,34,6,4,5⟩,.lattice Bases.axes169 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨625,27,34,6,4,5⟩,.lattice Bases.axes169 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 11008 64 23130933491920345123264951293415841345192351744854015800036647128998861940894425513786493235847546092613144716509248 rows=true := by decide +kernel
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

theorem part172 (i : Nat) (lo : 11008≤i) (hi : i<11072) : CachedGap i :=
  block_sound 11008 64 23130933491920345123264951293415841345192351744854015800036647128998861940894425513786493235847546092613144716509248 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
