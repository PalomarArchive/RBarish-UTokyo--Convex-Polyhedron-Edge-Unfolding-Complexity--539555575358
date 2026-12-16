module

public import ConvexUnfolding.Nets.Tables.H1LocalWitness
public import ConvexUnfolding.Nets.Tables.H1TreeView
public import ConvexUnfolding.Nets.Tables.H1GuardDisplacements
public import ConvexUnfolding.Nets.TheoremT.S6

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

An accepted guard cannot be internally connected. A connected guard tree
fires an archived tag. Both tag families give a common interior point in
the actual finite-height unfolding, which rejects its tree mask.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule

noncomputable section
private theorem h1_strict_trans (a b c : Rat) (h : a<b) (k : b<c) : a<c := by grind only

theorem h1_actual_guard (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (haccept : MaskAdapter.check (Labels.mesh x) mask=true)
    (j : Nat) (hj : j<13) : ¬GuardConnected (srcN x) mask j := by
  intro hcon
  have hr := Acyc.routeValid_of_check haccept
  have ha := Labels.guard_acyclic x src hx mask haccept j
  obtain ⟨par,hforest,hcut,htag⟩ := guard_fires (srcN x) mask j hj hcon ha
  obtain ⟨o,ho,_⟩ := Con.construct_spec x src hx (compressionBits (coeffHeight x)) (1/power (reliefExponent (coeffHeight x)))
  let I := Labels.recordInput x mask
  let Rr := 16*power (bitLength (1799+2*(schedP coeffHeight x o).N))
  let C := CT.C5 coeffHeight x o 4 Rr (I.length-1)
  let Γ := CT.G coeffHeight x o
  obtain ⟨Bod,q,U,hbod,hq,hU,hT,_⟩ := raw_reference_data x src hx o ho mask hr
  have hcount := Nat.le_of_eq (Labels.record_count x src hx mask hr)
  have hDL := body7_depth_bound coeffHeight x o I.length hcount
  have hR0 : 0≤Rr := Rat.mul_nonneg (by decide) (power_nonneg _)
  have hgap := thresholds_con7 coeffHeight x src hx o ho 4 Rr (I.length-1) (by decide) (by decide) hR0 Rat.le_refl hDL
  change C<sideGap x ∧ Γ<rowGap x at hgap
  have gap {s : Rat} (hs : rowGap x<s) : Γ<s := h1_strict_trans _ _ _ hgap.2 hs
  obtain ⟨ord,hord⟩ := exterior_record_orders x src hx mask hr
  let N := srcN x
  let P := h1RawTriangle (refP o) N
  let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
  let eps := h1GuardOrientation j
  let p := fun w => refP o (guardLabel N j w)
  let V := exteriorFrameField (P (guardOff j)) (Q (guardOff j)) x mask ord U
  let u := h1GuardUField j V
  have hp (w : Nat) (hw : w<71) : p w=h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint w) :=
    ((actual_footprint coeffHeight x src hx o ho) _ (h1_guard_vertex_lt j w hj hw)).trans (h1_footprint_image j w hj hw)
  obtain ⟨Y,hTT,hback⟩ := h1_tree_guard_view x src hx o ho mask hr Bod q hq ord hord U C Γ hT j hj hcon eps (h1_guard_orientation_unit j hj)
  obtain ⟨hEdge,hHub⟩ := h1_actual_guard_displacements x src hx o ho mask hr q hq ord hord U hU j hj hcon par hforest hcut
  have hArea := h1_guard_face_area p j hj hp
  have hov : OverlapWitness templateFaces.length Y := by
    rcases htag with ⟨t,ht,fire⟩|⟨t,ht,fire⟩
    · have hz : IsHelper t.1 := h1_edge_tag_helper ht
      have hnb := (h1_guard_neighbours t.1 hz).2.1 _ (hforest.1 t.1 hz)
      rw [fire.1] at hnb
      exact h1_local_edge_overlap x Y p u eps C Γ hTT hArea hgap.1 t.1 t.2.1 hz hnb
        (gap (hEdge t ht fire))
    · obtain ⟨h4,h14⟩ := hHub t ht fire
      exact h1_local_hub_overlap x Y p u eps C Γ hTT hArea hgap.1 (h1_hub_spoke_area x p j hj hp)
        (gap h4) (gap h14)
  have reject := CP.check_false_of_tree_overlap (Labels.mesh x) mask Bod hbod (hback hov)
  rw [haccept] at reject
  exact Bool.noConfusion reject

theorem h1_guard_spec : H1GuardSpec Labels.mesh srcN (fun x => ∃ src, BinarySource.parse x=some src) := by
  rintro x ⟨src,hx⟩ m hm j hj
  exact h1_actual_guard x src hx m hm j hj
end
end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_actual_guard
#print axioms ConvexUnfolding.SectionJ.Registered.h1_guard_spec
