module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix01
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix02
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix07
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix08

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 13440 through 13503
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨919,38,37,6,5,5⟩,.distance 6 1984962770170283049371462876545189085207767002343056393042725585782540633253575478216564968876050388919235039724),
  (⟨919,39,37,6,5,5⟩,.distance 6 1984962770170283049371462876545189085207767002343056393042725585782540633253575478216564968876050388919235039724),
  (⟨919,474,37,6,5,5⟩,.distance 6 1984962770170283049371462876545189085207767002343056393042725585782540633253575478216564968876050388919235039724),
  (⟨919,475,37,6,5,5⟩,.distance 6 1984962770170283049371462876545189085207767002343056393042725585782540633253575478216564968876050388919235039724),
  (⟨919,26,37,6,5,5⟩,.distance 6 1984962770170283049371462876545189085207767002343056393042725585782540633253575478216564968876050388919235039724),
  (⟨919,27,37,6,5,5⟩,.distance 6 1984962770170283049371462876545189085207767002343056393042725585782540633253575478216564968876050388919235039724)]
private def g1 : List (RowSpec × Method) := [
  (⟨920,26,37,6,4,5⟩,.lattice Bases.axes128 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨920,27,37,6,4,5⟩,.lattice Bases.axes128 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨920,29,37,6,4,5⟩,.lattice Bases.axes128 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨920,30,37,6,4,5⟩,.lattice Bases.axes128 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨920,38,25,6,4,5⟩,.lattice Bases.axes128 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨920,39,25,6,4,5⟩,.lattice Bases.axes128 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨920,38,28,6,4,5⟩,.lattice Bases.axes128 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨920,39,28,6,4,5⟩,.lattice Bases.axes128 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4)]
private def g2 : List (RowSpec × Method) := [
  (⟨920,38,473,6,5,5⟩,.distance 4 1569727524651732699661370329804483859889673811333813254014245513178424336289676835967377398106694586299270595654),
  (⟨920,39,473,6,5,5⟩,.distance 4 1569727524651732699661370329804483859889673811333813254014245513178424336289676835967377398106694586299270595654),
  (⟨920,38,25,6,5,5⟩,.distance 4 1569727524651732699661370329804483859889673811333813254014245513178424336289676835967377398106694586299270595654),
  (⟨920,39,25,6,5,5⟩,.distance 4 1569727524651732699661370329804483859889673811333813254014245513178424336289676835967377398106694586299270595654),
  (⟨920,474,37,6,5,5⟩,.distance 4 1569727524651732699661370329804483859889673811333813254014245513178424336289676835967377398106694586299270595654),
  (⟨920,475,37,6,5,5⟩,.distance 4 1569727524651732699661370329804483859889673811333813254014245513178424336289676835967377398106694586299270595654),
  (⟨920,26,37,6,5,5⟩,.distance 4 1569727524651732699661370329804483859889673811333813254014245513178424336289676835967377398106694586299270595654),
  (⟨920,27,37,6,5,5⟩,.distance 4 1569727524651732699661370329804483859889673811333813254014245513178424336289676835967377398106694586299270595654)]
private def g3 : List (RowSpec × Method) := [
  (⟨921,26,37,6,4,5⟩,.lattice Bases.axes125 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨921,27,37,6,4,5⟩,.lattice Bases.axes125 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨921,29,37,6,4,5⟩,.lattice Bases.axes125 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨921,30,37,6,4,5⟩,.lattice Bases.axes125 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨921,38,25,6,4,5⟩,.lattice Bases.axes125 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨921,39,25,6,4,5⟩,.lattice Bases.axes125 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨921,38,28,6,4,5⟩,.lattice Bases.axes125 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨921,39,28,6,4,5⟩,.lattice Bases.axes125 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def g4 : List (RowSpec × Method) := [
  (⟨922,26,37,6,4,5⟩,.lattice Bases.axes47 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨922,27,37,6,4,5⟩,.lattice Bases.axes47 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨922,29,37,6,4,5⟩,.lattice Bases.axes47 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨922,30,37,6,4,5⟩,.lattice Bases.axes47 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨922,38,25,6,4,5⟩,.lattice Bases.axes47 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨922,39,25,6,4,5⟩,.lattice Bases.axes47 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨922,38,28,6,4,5⟩,.lattice Bases.axes47 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨922,39,28,6,4,5⟩,.lattice Bases.axes47 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def g5 : List (RowSpec × Method) := [
  (⟨923,26,37,6,4,5⟩,.lattice Bases.axes29 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨923,27,37,6,4,5⟩,.lattice Bases.axes29 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4++(g5)))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 13440 64 24382095992946778828065317176681033107812141097802035703461342768472194656027358170187493257950302860945708622291008 rows=true := by decide +kernel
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

theorem part210 (i : Nat) (lo : 13440≤i) (hi : i<13504) : CachedGap i :=
  block_sound 13440 64 24382095992946778828065317176681033107812141097802035703461342768472194656027358170187493257950302860945708622291008 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
