module
public import ConvexUnfolding.Nets.Tables.SaturationDecoderCounts
public import ConvexUnfolding.Nets.Tables.SaturationGuardReach
public import ConvexUnfolding.Nets.Tables.SaturationBoundary
public import ConvexUnfolding.Nets.Labels.Layout
public import ConvexUnfolding.Nets.Canonical.ConBody
public import ConvexUnfolding.Nets.Tables.BeforeD2RootRejection

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The partial decoder on an accepted mask

The guard disconnections are the conclusion needed from H1. The full tree
supplies the component counts, the distinct upper ports and the single
lower rim on each component, before any assumption about baseline D2.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.H1Cert (GuardConnected)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered

theorem partial_decode_of_fullTree (N : Nat) (hN : 1≤N) (m s : List Bool)
    (hs : s.length=3*N)
    (ht : FullTree N 1797 2697 (extEnds N) (extPart 2697 (extPos N) m) s)
    (hg : ∀ j, j<13 → ¬GuardConnected N m j) :
    DecodeBeforeD2 N (extPart 2697 (extPos N) m) := by
  let e := extPart 2697 (extPos N) m
  have heLen : e.length=2697 := List.length_ofFn
  obtain ⟨hr,he,_,hguard,hbase,hparts⟩ := decoder_forest_counts N hN e s heLen hs ht
    (disconnected_guard_pair N m hg)
  have hA := hparts Region.exterior
  have hL := hparts Region.lower
  exact ⟨heLen,hr,
    List.all_eq_true.mpr (fun g h => beq_iff_eq.mpr (hguard g h)),
    List.all_eq_true.mpr (fun b h => beq_iff_eq.mpr (hbase b h)),hparts Region.upper,
    fullTree_upper_ports_distinct N hN e s ht hA,hL,fullTree_rims_unique N hN e s ht hL,hA,he⟩

theorem accepted_beforeD2 (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (m : W) (hm : m.length=(Labels.mesh x).edges.length)
    (hc : MaskAdapter.check (Labels.mesh x) m=true)
    (hg : ∀ j, j<13 → ¬GuardConnected (srcN x) m j) :
    DecodeBeforeD2 (srcN x) (extPart 2697 (extPos (srcN x)) m) := by
  have hCheck := CanB.check_spec_con Ext.coeffHeight Labels.body_valid
  have ht := ((hCheck x src hx m hm).mp hc).1
  let N := srcN x
  apply partial_decode_of_fullTree N (Val.srcN_pos x src hx) m (srcPart (3*N) (srcPos N) m)
    List.length_ofFn _ hg
  simpa only [N,srcOf,layoutOf,ExteriorCount.layout,Kext,srcN_of_parse hx] using ht

#print axioms accepted_beforeD2
end ConvexUnfolding.SectionK.Saturation
