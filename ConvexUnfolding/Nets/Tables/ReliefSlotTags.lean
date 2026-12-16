module
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagBlock00
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagBlock01
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagBlock02
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagBlock03
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagBlock04
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagBlock05
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding the stored face tags to the physical winding slots
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
theorem face_tags (a : Nat) (h : a<faceCount) : faceTagValid a=true := by
  change a<5254 at h
  by_cases h896 : a<896
  · exact slotTags0 _ (by omega) h896
  by_cases h1792 : a<1792
  · exact slotTags896 _ (by omega) h1792
  by_cases h2688 : a<2688
  · exact slotTags1792 _ (by omega) h2688
  by_cases h3584 : a<3584
  · exact slotTags2688 _ (by omega) h3584
  by_cases h4480 : a<4480
  · exact slotTags3584 _ (by omega) h4480
  exact slotTags4480 _ (by omega) h
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
