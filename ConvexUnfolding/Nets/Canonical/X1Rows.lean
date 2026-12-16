module

public import ConvexUnfolding.Nets.Canonical.X1Rows00
public import ConvexUnfolding.Nets.Canonical.X1Rows01
public import ConvexUnfolding.Nets.Canonical.X1Rows02
public import ConvexUnfolding.Nets.Canonical.X1Rows03
public import ConvexUnfolding.Nets.Canonical.X1Rows04
public import ConvexUnfolding.Nets.Canonical.X1Rows05
public import ConvexUnfolding.Nets.Canonical.X1Rows06
public import ConvexUnfolding.Nets.Canonical.X1Rows07
public import ConvexUnfolding.Nets.Canonical.X1Rows08
public import ConvexUnfolding.Nets.Canonical.X1Rows09
public import ConvexUnfolding.Nets.Canonical.X1Rows10
public import ConvexUnfolding.Nets.Canonical.X1Rows11
public import ConvexUnfolding.Nets.Canonical.X1Rows12
public import ConvexUnfolding.Nets.Canonical.X1Rows13
public import ConvexUnfolding.Nets.Canonical.X1Rows14
public import ConvexUnfolding.Nets.Canonical.X1Rows15
public import ConvexUnfolding.Nets.Canonical.X1Rows16
public import ConvexUnfolding.Nets.Canonical.X1Rows17
public import ConvexUnfolding.Nets.Canonical.X1Rows18
public import ConvexUnfolding.Nets.Canonical.X1Rows19
public import ConvexUnfolding.Nets.Canonical.X1Rows20
public import ConvexUnfolding.Nets.Canonical.X1Rows21
public import ConvexUnfolding.Nets.Canonical.X1Rows22
public import ConvexUnfolding.Nets.Canonical.X1Rows23
public import ConvexUnfolding.Nets.Canonical.X1Rows24
public import ConvexUnfolding.Nets.Canonical.X1Rows25
public import ConvexUnfolding.Nets.Canonical.X1Rows26
public import ConvexUnfolding.Nets.Canonical.X1Rows27
public import ConvexUnfolding.Nets.Canonical.X1Rows28
public import ConvexUnfolding.Nets.Canonical.X1Rows29
public import ConvexUnfolding.Nets.Canonical.X1Rows30
public import ConvexUnfolding.Nets.Canonical.X1Rows31
public import ConvexUnfolding.Nets.Canonical.X1Rows32
public import ConvexUnfolding.Nets.Canonical.X1Rows33
public import ConvexUnfolding.Nets.Canonical.X1Rows34
public import ConvexUnfolding.Nets.Canonical.X1Rows35
public import ConvexUnfolding.Nets.Canonical.X1Rows36
public import ConvexUnfolding.Nets.Canonical.X1Rows37
public import ConvexUnfolding.Nets.Canonical.X1Rows38
public import ConvexUnfolding.Nets.Canonical.X1Rows39
public import ConvexUnfolding.Nets.Canonical.X1Rows40
public import ConvexUnfolding.Nets.Canonical.X1Rows41
public import ConvexUnfolding.Nets.Canonical.X1Rows42
public import ConvexUnfolding.Nets.Canonical.X1Rows43
public import ConvexUnfolding.Nets.Canonical.X1Rows44
public import ConvexUnfolding.Nets.Canonical.X1Rows45
public import ConvexUnfolding.Nets.Canonical.X1Rows46
public import ConvexUnfolding.Nets.Canonical.X1Rows47
public import ConvexUnfolding.Nets.Canonical.X1Rows48
public import ConvexUnfolding.Nets.Canonical.X1Rows49
public import ConvexUnfolding.Nets.Canonical.X1Rows50
public import ConvexUnfolding.Nets.Canonical.X1Rows51
public import ConvexUnfolding.Nets.Canonical.X1Rows52
public import ConvexUnfolding.Nets.Canonical.X1Rows53
public import ConvexUnfolding.Nets.Canonical.X1Rows54
public import ConvexUnfolding.Nets.Canonical.X1Rows55
public import ConvexUnfolding.Nets.Canonical.X1Rows56
public import ConvexUnfolding.Nets.Canonical.X1Rows57

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Bounded canonical nominal contact margin checks

Every coefficient is computed from the registered nominal slot family.
No row coefficient table or additional correctness premise is introduced.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext

theorem canonical_contact_index (i : Nat) (hi : i<1853) :
    nominalContactCheck (CanB.candFlat.getD i (0,0,0,[]))=true := by
  by_cases h0 : i<32
  · exact List.all_eq_true.mp x1_rows_0 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1 : i<64
  · exact List.all_eq_true.mp x1_rows_1 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2 : i<96
  · exact List.all_eq_true.mp x1_rows_2 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h3 : i<128
  · exact List.all_eq_true.mp x1_rows_3 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h4 : i<160
  · exact List.all_eq_true.mp x1_rows_4 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h5 : i<192
  · exact List.all_eq_true.mp x1_rows_5 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h6 : i<224
  · exact List.all_eq_true.mp x1_rows_6 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h7 : i<256
  · exact List.all_eq_true.mp x1_rows_7 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h8 : i<288
  · exact List.all_eq_true.mp x1_rows_8 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h9 : i<320
  · exact List.all_eq_true.mp x1_rows_9 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h10 : i<352
  · exact List.all_eq_true.mp x1_rows_10 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h11 : i<384
  · exact List.all_eq_true.mp x1_rows_11 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h12 : i<416
  · exact List.all_eq_true.mp x1_rows_12 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h13 : i<448
  · exact List.all_eq_true.mp x1_rows_13 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h14 : i<480
  · exact List.all_eq_true.mp x1_rows_14 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h15 : i<512
  · exact List.all_eq_true.mp x1_rows_15 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h16 : i<544
  · exact List.all_eq_true.mp x1_rows_16 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h17 : i<576
  · exact List.all_eq_true.mp x1_rows_17 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h18 : i<608
  · exact List.all_eq_true.mp x1_rows_18 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h19 : i<640
  · exact List.all_eq_true.mp x1_rows_19 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h20 : i<672
  · exact List.all_eq_true.mp x1_rows_20 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h21 : i<704
  · exact List.all_eq_true.mp x1_rows_21 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h22 : i<736
  · exact List.all_eq_true.mp x1_rows_22 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h23 : i<768
  · exact List.all_eq_true.mp x1_rows_23 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h24 : i<800
  · exact List.all_eq_true.mp x1_rows_24 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h25 : i<832
  · exact List.all_eq_true.mp x1_rows_25 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h26 : i<864
  · exact List.all_eq_true.mp x1_rows_26 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h27 : i<896
  · exact List.all_eq_true.mp x1_rows_27 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h28 : i<928
  · exact List.all_eq_true.mp x1_rows_28 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h29 : i<960
  · exact List.all_eq_true.mp x1_rows_29 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h30 : i<992
  · exact List.all_eq_true.mp x1_rows_30 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h31 : i<1024
  · exact List.all_eq_true.mp x1_rows_31 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h32 : i<1056
  · exact List.all_eq_true.mp x1_rows_32 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h33 : i<1088
  · exact List.all_eq_true.mp x1_rows_33 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h34 : i<1120
  · exact List.all_eq_true.mp x1_rows_34 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h35 : i<1152
  · exact List.all_eq_true.mp x1_rows_35 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h36 : i<1184
  · exact List.all_eq_true.mp x1_rows_36 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h37 : i<1216
  · exact List.all_eq_true.mp x1_rows_37 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h38 : i<1248
  · exact List.all_eq_true.mp x1_rows_38 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h39 : i<1280
  · exact List.all_eq_true.mp x1_rows_39 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h40 : i<1312
  · exact List.all_eq_true.mp x1_rows_40 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h41 : i<1344
  · exact List.all_eq_true.mp x1_rows_41 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h42 : i<1376
  · exact List.all_eq_true.mp x1_rows_42 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h43 : i<1408
  · exact List.all_eq_true.mp x1_rows_43 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h44 : i<1440
  · exact List.all_eq_true.mp x1_rows_44 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h45 : i<1472
  · exact List.all_eq_true.mp x1_rows_45 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h46 : i<1504
  · exact List.all_eq_true.mp x1_rows_46 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h47 : i<1536
  · exact List.all_eq_true.mp x1_rows_47 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h48 : i<1568
  · exact List.all_eq_true.mp x1_rows_48 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h49 : i<1600
  · exact List.all_eq_true.mp x1_rows_49 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h50 : i<1632
  · exact List.all_eq_true.mp x1_rows_50 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h51 : i<1664
  · exact List.all_eq_true.mp x1_rows_51 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h52 : i<1696
  · exact List.all_eq_true.mp x1_rows_52 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h53 : i<1728
  · exact List.all_eq_true.mp x1_rows_53 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h54 : i<1760
  · exact List.all_eq_true.mp x1_rows_54 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h55 : i<1792
  · exact List.all_eq_true.mp x1_rows_55 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h56 : i<1824
  · exact List.all_eq_true.mp x1_rows_56 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp x1_rows_57 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

theorem canonical_contact_checked (c : ContactCode) (hc : c∈CanB.candFlat) :
    nominalContactCheck c=true := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
  have hlen : CanB.candFlat.length=1853 := by decide +kernel
  have he : CanB.candFlat.getD i (0,0,0,[])=CanB.candFlat[i] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl
  rw [←he]
  exact canonical_contact_index i (by omega)

/-- All listed nominal-model contacts pass at every actual box point. -/
theorem canonical_nominal_contacts (N T : Nat) (hT : 1≤T)
    (c : ContactCode) (hc : c∈CanB.candFlat) :
    acceptFirstOrder (CanB.expectC (CanB.triL c.2.1) (CanB.triL c.1) c.2.2.1 c.2.2.2)
      (fun r => det2 r.2.2 (sub2 (nominalSlotValue N T c.1 r.2.1)
        (nominalSlotValue N T c.2.1 r.1)))=true :=
  nominalContactCheck_sound c (canonical_contact_checked c hc) N T hT

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_nominal_contacts
