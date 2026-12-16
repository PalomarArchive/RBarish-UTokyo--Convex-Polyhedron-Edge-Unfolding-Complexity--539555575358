module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootMissingBaseline
public import ConvexUnfolding.Nets.Fibers.ScoreOwn
public import ConvexUnfolding.Nets.Tables.RootBaselineActual
public import ConvexUnfolding.Nets.Tables.RootHelperField
public import ConvexUnfolding.Nets.Fibers.FiberRoots
public import ConvexUnfolding.Nets.Fibers.ScoreSrcPos

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Scores at roots with a forbidden source load or a retained active baseline
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootCutGeometry
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.RootHelpers
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.ConnectedDevelopment

noncomputable section

def forbiddenRoot (N T : Nat) (ws owner : List Nat) (c : Nat) (S : List Nat) : Prop :=
  ((c=0 ∨ c=1) ∧ ReliefSelection.baselineLoad c*T+1 ≤
    SATWeights.choose ws (owner.map (fun v => v==c))) ∨
  ((c=0 ∨ c=1) ∧ L43.baseOf c ∉ S ∧ 1 ≤ SATWeights.choose ws (owner.map (fun v => v==c))) ∨
  (c=2 ∧ ∃ i, i<N ∧ owner.getD i 0=2)

theorem actual_corrected_source_scan (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=SourceFlat.label (srcN x) f k)
    (hs : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
      (fun f k => Ext.refH o (SourceFlat.label (srcN x) f k)) 0 (sourceCornerField x mask ord U))
    (i : Nat) (hi : i<srcN x) :
    kap (Ext.refP o) (treeVertexField x mask U) (fun a b => Labels.faceInTree x mask (ST.lfR (srcN x) a b))
      (285+i) (ST.nbAll (srcN x) (285+i))=(referenceCurvatures Ext.coeffHeight x o).getD i 0 := by
  let N := srcN x
  let rest := fun a b => 2*N+1+DF.lfE a b
  have he : kap (Ext.refP o) (treeVertexField x mask U) (fun a b => Labels.faceInTree x mask (ST.lfR N a b))
      (285+i) (ST.nbAll N (285+i)) = kap (Ext.refP o) (treeVertexField x mask U)
      (fun a b => Labels.faceInTree x mask (DS.lfP N rest a b)) (285+i) (DS.nbS N (285+i)) := by
    simp only [ST.nbAll,ite_eq_right (by omega : ¬285+i<3),ite_eq_left (by omega : 285≤285+i)]
    unfold kap
    apply lsum_congr
    intro w _
    dsimp only
    rw [ST.lfR_src N (285+i) w (Or.inl (by omega)),ST.lfR_src N w (285+i) (Or.inr (by omega))]
  rw [he,tree_source_curvature x src hx mask hr ord U hord (Ext.refP o) rest i hi]
  exact reference_source_kap_scan Ext.coeffHeight x src hx o href _ hs rest _
    (reference_curvature_scan Ext.coeffHeight x src hx o href) i hi

theorem actual_root_score (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=SourceFlat.label (srcN x) f k)
    (hs : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
      (fun f k => Ext.refH o (SourceFlat.label (srcN x) f k)) 0 (sourceCornerField x mask ord U))
    (he : UpperStrain (srcN x) (Ext.refP o) (Ext.refH o)
      (fun q => treeVertexField x mask U (exteriorTreeFace x mask q)))
    (owner : List Nat) (ho : IsOwnerWord (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask) owner)
    (c y : Nat) (hc : c=0 ∨ c=1 ∨ c=2) (hy : y∈G4.candidates c) (S : List Nat) (hSn : S.Nodup)
    (hSd : ∀ w, w∈S ↔ L43.Desc (MC.Kmask (srcN x) mask) c y w)
    (hshape : ∀ z∈S, z=c ∨ MC.Src (srcN x) z ∨ z=L43.baseOf c ∨ G4.isHelper (G4.guardOf c) z=true)
    (hbad : forbiddenRoot (srcN x) (srcT x) o.compiled.weights owner c S) :
    qS (Ext.refP o) (treeVertexField x mask U) (fun a b => Labels.faceInTree x mask (ST.lfR (srcN x) a b))
      (ST.nbAll (srcN x)) S (sub (Ext.refP o y) (Ext.refP o c)) (Ext.refP o c) <
        -((SourcePlacementInputs.nu/(srcT x : Rat))/64) := by
  let H := Ext.coeffHeight
  let N := srcN x
  let T := srcT x
  let L := compressionBits (H x)
  let ws := o.compiled.weights
  let ks := referenceCurvatures H x o
  let lf := fun a b => Labels.faceInTree x mask (ST.lfR N a b)
  let nb := ST.nbAll N
  let u := treeVertexField x mask U
  let sel := owner.map (fun v => v==c)
  let r := Con.relief N T (1/power (reliefExponent (H x)))
  obtain ⟨hrun,hkey,hN,hT,hn,ht,hw,hwSum⟩ := reference_source_data H x src hx o href
  have hscan := reference_curvature_scan H x src hx o href
  have hk : ActualSourceCurvatures.curvatureList
      (SourceOverlay.macroOverlay o.fixedState o.compiled.target L ws
        (SourceFinitePrecision.initialBits o.compiled.target ws.length L))
      (SourceReferenceSplice.fullLabels ws.length) 285 ws.length=some ks := by
    simpa only [ws,ks,Con.pointStore,hN,L] using hscan
  have hpos := SPos.hposS_ref H x src hx o href
  have hhelp (z : Nat) (_ : z ∈ S) (hz : G4.isHelper (G4.guardOf c) z = true) :
      0≤kap (Ext.refP o) u lf z (nb z) :=
    actual_tree_helper_nonnegative x src hx mask o href U he c z (by omega) hz
  have hkp (i : Nat) (hi : i<ws.length) (_ : 285+i∈S) :
      kap (Ext.refP o) u lf (285+i) (nb (285+i))=ks.getD i 0 :=
    actual_corrected_source_scan x src hx mask hr o href ord U hord hs i (by simpa only [ws,hN] using hi)
  have hbl : 10≤L43.baseOf c ∧ L43.baseOf c<217 := by
    obtain ⟨b0,b1,b2⟩ := L43.base_vals
    rcases hc with rfl|rfl|rfl <;> omega
  have hkC (_ : L43.baseOf c∈S) : kap (Ext.refP o) u lf (L43.baseOf c) (nb (L43.baseOf c)) =
      ReliefSelection.baselineRelief c o.compiled.target * ReliefSelection.baselineRelief c o.compiled.target /
        ReliefSelection.baselineFactor c := by
    have base := RootBaseline.tree_baseline_curvature H x mask src hx o href c (by omega) U he
    dsimp only [nb,lf]
    rw [ST.nbAll,ite_eq_right (by omega),ite_eq_right (by omega),hT]
    rw [←base]
    unfold kap
    apply lsum_congr
    intro w _
    dsimp only
    rw [ST.lfR_eq N (L43.baseOf c) w (by omega),ST.lfR_eq N w (L43.baseOf c) (by omega)]
  have hdom : ∀ z∈S, z=c ∨ MC.Src ws.length z ∨ z=L43.baseOf c ∨ G4.isHelper (G4.guardOf c) z=true := by
    simpa only [ws,hN] using hshape
  have hsel : sel.length=ws.length := by simp only [sel,List.length_map,ho.1,ws,hN]
  have hown : ∀ i, i<ws.length → sel.getD i false=true → 285+i∈S := by
    simpa only [ws,hN] using SOwn.hown_cand N mask owner ho c hc y hy S hSd
  change qS (Ext.refP o) u lf nb S (sub (Ext.refP o y) (Ext.refP o c)) (Ext.refP o c)<_
  rw [←hT]
  rcases hbad with ⟨h01,hload⟩ | ⟨h01,hbase,hload⟩ | ⟨rfl,i,hi,howner⟩
  · apply SRoot.hqx_root01 H x src hx o href _ hrun o.compiled.target L ws r _ hkey hn ht hw hwSum ks hk c h01
      sel hsel (by simpa only [hT] using hload) y hy S hSn hdom (Ext.refP o) u lf nb (fun _ _ => rfl)
      hpos hhelp hkp hown _ (SBase.baselineRelief_sq c _) hkC
  · exact SRoot.hqx_root01_without_baseline H x src hx o href _ hrun o.compiled.target L ws r _ hkey
      hn ht hw hwSum ks hk c h01 sel hsel hload y hy S hSn hdom (Ext.refP o) u lf nb
      (fun _ _ => rfl) hpos hhelp hkp hown hbase
  · exact SRoot.hqx_root2 H x src hx o href _ hrun o.compiled.target L ws r _ hkey hn ht hw hwSum ks hk
      y hy S hSn hdom (Ext.refP o) u lf nb (fun _ _ => rfl) hpos hhelp hkp i
      (by simpa only [ws,hN] using hi) ((hSd _).mpr (SOwn.own_desc N mask owner ho 2 y
        (SOwn.cand_range 2 hc y hy).1 (SOwn.cand_range 2 hc y hy).2 i hi howner)) _
      (SBase.baselineRelief_sq 2 _) hkC

end
end ConvexUnfolding.SectionK.RootCutGeometry

#print axioms ConvexUnfolding.SectionK.RootCutGeometry.actual_root_score
