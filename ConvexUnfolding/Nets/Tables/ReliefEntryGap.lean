module
public import ConvexUnfolding.Nets.Tables.ReliefRecordCertified
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup00
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup01
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup02
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup03
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup04
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup05
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup06
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup07
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup08
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup09
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup10
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup11
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup12
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup13
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup14
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup15
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup16
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup17
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup18
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup19
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup20
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup21
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup22
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup23
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup24
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup25
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup26
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup27
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup28
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup29
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup30
public import ConvexUnfolding.Nets.Tables.ReliefEntryGroup31

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The integer winding gap at every certified representative contact
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem certified_entry_gap (i : Nat) (hi : i<caseCount) : EntryGap i := by
  change i<32174 at hi
  have h : EntryGap i ∨ CachedGap i := by
    by_cases pos16384 : i<16384
    ·
      by_cases pos8192 : i<8192
      ·
        by_cases pos4096 : i<4096
        ·
          by_cases pos2048 : i<2048
          ·
            by_cases pos1024 : i<1024
            ·
              exact EntryGroups.group0 i (by omega) (by omega)
            ·
              exact EntryGroups.group1 i (by omega) (by omega)
          ·
            by_cases pos3072 : i<3072
            ·
              exact EntryGroups.group2 i (by omega) (by omega)
            ·
              exact EntryGroups.group3 i (by omega) (by omega)
        ·
          by_cases pos6144 : i<6144
          ·
            by_cases pos5120 : i<5120
            ·
              exact EntryGroups.group4 i (by omega) (by omega)
            ·
              exact EntryGroups.group5 i (by omega) (by omega)
          ·
            by_cases pos7168 : i<7168
            ·
              exact EntryGroups.group6 i (by omega) (by omega)
            ·
              exact EntryGroups.group7 i (by omega) (by omega)
      ·
        by_cases pos12288 : i<12288
        ·
          by_cases pos10240 : i<10240
          ·
            by_cases pos9216 : i<9216
            ·
              exact EntryGroups.group8 i (by omega) (by omega)
            ·
              exact EntryGroups.group9 i (by omega) (by omega)
          ·
            by_cases pos11264 : i<11264
            ·
              exact EntryGroups.group10 i (by omega) (by omega)
            ·
              exact EntryGroups.group11 i (by omega) (by omega)
        ·
          by_cases pos14336 : i<14336
          ·
            by_cases pos13312 : i<13312
            ·
              exact EntryGroups.group12 i (by omega) (by omega)
            ·
              exact EntryGroups.group13 i (by omega) (by omega)
          ·
            by_cases pos15360 : i<15360
            ·
              exact EntryGroups.group14 i (by omega) (by omega)
            ·
              exact EntryGroups.group15 i (by omega) (by omega)
    ·
      by_cases pos24576 : i<24576
      ·
        by_cases pos20480 : i<20480
        ·
          by_cases pos18432 : i<18432
          ·
            by_cases pos17408 : i<17408
            ·
              exact EntryGroups.group16 i (by omega) (by omega)
            ·
              exact EntryGroups.group17 i (by omega) (by omega)
          ·
            by_cases pos19456 : i<19456
            ·
              exact EntryGroups.group18 i (by omega) (by omega)
            ·
              exact EntryGroups.group19 i (by omega) (by omega)
        ·
          by_cases pos22528 : i<22528
          ·
            by_cases pos21504 : i<21504
            ·
              exact EntryGroups.group20 i (by omega) (by omega)
            ·
              exact EntryGroups.group21 i (by omega) (by omega)
          ·
            by_cases pos23552 : i<23552
            ·
              exact EntryGroups.group22 i (by omega) (by omega)
            ·
              exact EntryGroups.group23 i (by omega) (by omega)
      ·
        by_cases pos28672 : i<28672
        ·
          by_cases pos26624 : i<26624
          ·
            by_cases pos25600 : i<25600
            ·
              exact EntryGroups.group24 i (by omega) (by omega)
            ·
              exact EntryGroups.group25 i (by omega) (by omega)
          ·
            by_cases pos27648 : i<27648
            ·
              exact EntryGroups.group26 i (by omega) (by omega)
            ·
              exact EntryGroups.group27 i (by omega) (by omega)
        ·
          by_cases pos30720 : i<30720
          ·
            by_cases pos29696 : i<29696
            ·
              exact EntryGroups.group28 i (by omega) (by omega)
            ·
              exact EntryGroups.group29 i (by omega) (by omega)
          ·
            by_cases pos31744 : i<31744
            ·
              exact EntryGroups.group30 i (by omega) (by omega)
            ·
              exact EntryGroups.group31 i (by omega) (by omega)

  exact h.elim id (RecordCache.entry_gap i hi)

#print axioms certified_entry_gap
end ConvexUnfolding.SectionK.ReliefPackets.Winding
