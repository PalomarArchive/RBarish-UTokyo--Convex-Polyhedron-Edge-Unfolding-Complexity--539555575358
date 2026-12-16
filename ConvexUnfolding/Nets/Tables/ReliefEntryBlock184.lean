module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix05
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix10
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix11

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 11776 through 11839
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨823,26,34,6,5,5⟩,.distance 4 1639303040258783483787233667630032080671619006916409189454860530019100375241189826441730936225883071214324236079),
  (⟨823,27,34,6,5,5⟩,.distance 4 1639303040258783483787233667630032080671619006916409189454860530019100375241189826441730936225883071214324236079)]
private def g1 : List (RowSpec × Method) := [
  (⟨639,26,37,6,4,5⟩,.lattice Bases.axes172 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨639,27,37,6,4,5⟩,.lattice Bases.axes172 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨639,26,34,6,4,5⟩,.lattice Bases.axes172 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨639,27,34,6,4,5⟩,.lattice Bases.axes172 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨639,38,25,6,4,5⟩,.lattice Bases.axes172 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨639,39,25,6,4,5⟩,.lattice Bases.axes172 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨639,35,25,6,4,5⟩,.lattice Bases.axes172 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨639,36,25,6,4,5⟩,.lattice Bases.axes172 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def g2 : List (RowSpec × Method) := [
  (⟨640,26,37,6,4,5⟩,.lattice Bases.axes186 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨640,27,37,6,4,5⟩,.lattice Bases.axes186 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨640,26,34,6,4,5⟩,.lattice Bases.axes186 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨640,27,34,6,4,5⟩,.lattice Bases.axes186 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨640,38,25,6,4,5⟩,.lattice Bases.axes186 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨640,39,25,6,4,5⟩,.lattice Bases.axes186 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨640,35,25,6,4,5⟩,.lattice Bases.axes186 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨640,36,25,6,4,5⟩,.lattice Bases.axes186 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def g3 : List (RowSpec × Method) := [
  (⟨640,26,37,6,4,4⟩,.distance 6 779948185318202148171558293313311540980138474431090958817782209663983651933806327168033745008870858624359),
  (⟨640,27,37,6,4,4⟩,.modular [(3,1072682734803403070),(5,115690411323754444224),(6,1403296340644374803),(7,71)]),
  (⟨640,26,473,6,4,4⟩,.distance 6 779948185318202148171558293313311540980138474431090958817782209663983651933806327168033745008870858624359),
  (⟨640,27,473,6,4,4⟩,.modular [(3,1072682734803403070),(5,115690411323754444224),(6,1403296340644374803),(7,71)]),
  (⟨640,26,25,6,4,4⟩,.distance 6 779948185318202148171558293313311540980138474431090958817782209663983651933806327168033745008870858624359),
  (⟨640,27,25,6,4,4⟩,.modular [(3,1072682734803403070),(5,115690411323754444224),(6,1403296340644374803),(7,71)]),
  (⟨640,38,25,6,4,4⟩,.distance 6 779948185318202148171558293313311540980138474431090958817782209663983651933806327168033745008870858624359),
  (⟨640,39,25,6,4,4⟩,.modular [(3,1072682734803403070),(5,115690411323754444224),(6,1403296340644374803),(7,71)]),
  (⟨640,474,25,6,4,4⟩,.distance 6 779948185318202148171558293313311540980138474431090958817782209663983651933806327168033745008870858624359),
  (⟨640,475,25,6,4,4⟩,.modular [(3,1072682734803403070),(5,115690411323754444224),(6,1403296340644374803),(7,71)])]
private def g4 : List (RowSpec × Method) := [
  (⟨824,26,34,6,4,5⟩,.lattice Bases.axes90 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨824,27,34,6,4,5⟩,.lattice Bases.axes90 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨824,35,25,6,4,5⟩,.lattice Bases.axes90 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨824,36,25,6,4,5⟩,.lattice Bases.axes90 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4)]
private def g5 : List (RowSpec × Method) := [
  (⟨824,35,473,6,5,5⟩,.distance 4 1713709932517863872030276315140632469352743960913736632260900366887217990674623832027825017250599544044340554207),
  (⟨824,36,473,6,5,5⟩,.distance 4 1713709932517863872030276315140632469352743960913736632260900366887217990674623832027825017250599544044340554207),
  (⟨824,35,25,6,5,5⟩,.distance 4 1713709932517863872030276315140632469352743960913736632260900366887217990674623832027825017250599544044340554207),
  (⟨824,36,25,6,5,5⟩,.distance 4 1713709932517863872030276315140632469352743960913736632260900366887217990674623832027825017250599544044340554207)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4++(g5)))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 11776 64 21880076003256658451642917395405607698449721598733823877113201973805701796368176750237056833531316461480820552761408 rows=true := by decide +kernel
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
set_option maxRecDepth 16000 in
private theorem p5 : rowsOK g5=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 (rowsOK_append _ _ p2 (rowsOK_append _ _ p3 (rowsOK_append _ _ p4 p5)))))

theorem part184 (i : Nat) (lo : 11776≤i) (hi : i<11840) : CachedGap i :=
  block_sound 11776 64 21880076003256658451642917395405607698449721598733823877113201973805701796368176750237056833531316461480820552761408 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
