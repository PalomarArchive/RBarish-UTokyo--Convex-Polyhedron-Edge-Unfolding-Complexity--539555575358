module

public import ConvexUnfolding.Nets.Registered.RegTools
public import ConvexUnfolding.Nets.Registered.SourceInterface
public import ConvexUnfolding.Nets.Registered.Relief

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered `constructW`: definition and `PolyTime`

Module `ConvexUnfolding.Nets.Registered.ConstructW`.

`constructWOf reliefW samplesW` maps the core input `a = pairWords x 1^H` to the circuit-body word
`pairWords prog facets`:
* `prog` = the constant macro words ++ the history emission (a `mapWith` over constant per-step
  block words, each prefixed by `.constant` of the step's relief read by `nthWord` from `reliefW a`)
  ++ the source blocks (a `mapWith` over the unary indices `1^j` producing the six gradient constants
  of block `j` and the constant relative block shifted to the base `histLen + Lb·j`) ++ the final block;
* `facets` = `spliceW` of the constant fixed facet words and the computed source facet words.

The gradients come from `gradW` applied to the root sample `(rootY, 0)` and the sample list
`samplesW a` (parameter with spec `SamplesWSpec`; `samplesW` is plugged in by
`ConvexUnfolding.Nets.Registered.ConstructFinal`).

Proved here: only `constructWOf_polyTime : PolyTime reliefW → PolyTime samplesW →
PolyTime (constructWOf reliefW samplesW)` (all inputs). The meaning (`ConstructSpec`) is in
`ConvexUnfolding.Nets.Registered.ConstructWSpec`; the unconditional instantiation in `ConvexUnfolding.Nets.Registered.ConstructFinal`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList nthWord nthWord_spec nthWord_polyTime
  nonemptyWord nonemptyWord_spec nonemptyWord_polyTime encodeList_length)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.SourceFanGeometry (Gradient)

/-! ## The samples parameter -/

/-- The specification of the registered actual source samples. `Reg3.samplesW` satisfies it
(`samplesW_specR` in `ConvexUnfolding.Nets.Registered.ConstructFinal`). -/
def SamplesWSpec (samplesW : W → W) (H : W → Nat) : Prop :=
  ∀ x src, BinarySource.parse x=some src →
    ∃ sws, samplesW (pairWords x (List.replicate (H x) true))=encodeList sws ∧
      ListRel Reg3.SampleRep sws (actSamples x (SectionB.FiniteSchedule.compressionBits (H x)))

def rootSW : W := pairWords (ratWord SectionC.SourcePlacement.rootY) (ratWord 0)

theorem rootSW_rep : Reg3.SampleRep rootSW (SectionC.SourcePlacement.rootY,0) :=
  ⟨_,_,rfl,ratWord_represents _,ratWord_represents _⟩

/-! ## Constant words -/

def macroWs : List W := SectionC.MacroCircuitData.program.map instrWord

def elemsH : List W :=
  (List.range baseBlocks.length).map fun k => pairWords (rep k) (encodeList ((baseBlocks.getD k []).map instrWord))

def relRegWs : W := encodeList (relReg.map relWord)
def relFinWs : W := encodeList (relFin.map relWord)
def fixedFWs : List W := fixedRegs.map facetWordOf

/-! ## The registered program -/

/-- History element: input `pairWords reliefList (pairWords 1^k blockWords)`. -/
def hElem : W → W :=
  pairWith (pairWith (constWord (natBits 0)) (nthWord ∘ pairWith firstWord (firstWord ∘ secondWord)))
    (secondWord ∘ secondWord)

def gradF (samplesW : W → W) : W → W := Reg3.gradW ∘ pairWith (constWord rootSW) samplesW

/-- Unary count of the tail gradients, from the gradient word. -/
def mU : W → W := unaryClampW ∘ pairWith (countW ∘ secondWord) secondWord

def baseUF : W → W := budgetW Lb histLen

/-- Regular block words: input `pairWords gradientList 1^j`. -/
def rElem : W → W :=
  let gj := nthWord
  let gj1 := nthWord ∘ pairWith firstWord (Reg3.catF secondWord (constWord [true]))
  Reg3.catF
    (Reg3.listOf [cw ∘ firstWord ∘ gj,cw ∘ secondWord ∘ gj,cw ∘ sqnW ∘ gj,
      cw ∘ firstWord ∘ gj1,cw ∘ secondWord ∘ gj1,cw ∘ sqnW ∘ gj1])
    (mapWith shiftInstrW ∘ pairWith (baseUF ∘ secondWord) (constWord relRegWs))

/-- Final block words: input the gradient list word. -/
def finW : W → W :=
  let gm := nthWord ∘ pairWith (fun w => w) mU
  Reg3.catF (Reg3.listOf [cw ∘ firstWord ∘ gm,cw ∘ secondWord ∘ gm,cw ∘ sqnW ∘ gm])
    (mapWith shiftInstrW ∘ pairWith (baseUF ∘ mU) (constWord relFinWs))

def srcPartW : W → W :=
  Reg3.catF (flatW ∘ mapWith rElem ∘ pairWith (fun w => w) (rangeW ∘ mU)) finW

def histPartOf (reliefW : W → W) (E : W) : W → W := flatW ∘ mapWith hElem ∘ pairWith reliefW (constWord E)

def histPartW (reliefW : W → W) : W → W := histPartOf reliefW (encodeList elemsH)

theorem histPartOf_apply (reliefW : W → W) (E a : W) :
    histPartOf reliefW E a=flatW (mapWith hElem (pairWords (reliefW a) E)) := rfl

def quadFW (f1 f2 f3 f4 : W → W) : W → W := pairWith f1 (pairWith f2 (pairWith f3 f4))

def prevW : W → W :=
  condWord nonemptyWord (uPointW regRes 4 5 6 ∘ baseUF ∘ SectionE.RegisteredWordViews.tailWord)
    (constWord (pointWordOf r2R))

/-- Facet words of block `j`: input `1^j`. -/
def fElem : W → W :=
  Reg3.listOf [quadFW prevW (constWord (pointWordOf r0R)) (uPointW regRes 4 5 6 ∘ baseUF) (uPointW regRes 0 1 2 ∘ baseUF),
    quadFW (constWord (pointWordOf r1R)) prevW (uPointW regRes 4 5 6 ∘ baseUF) (uPointW regRes 3 1 2 ∘ baseUF)]

def finFW : W → W :=
  Reg3.listOf [quadFW (constWord (pointWordOf r0R)) (constWord (pointWordOf r1R)) prevW (uPointW finRes 0 1 2 ∘ baseUF)]

/-- Source facet words: input the gradient list word. -/
def srcFacetsW : W → W :=
  Reg3.catF (flatW ∘ mapWith (fElem ∘ secondWord) ∘ pairWith (constWord []) (rangeW ∘ mU)) (finFW ∘ mU)

/-- The program with its two constant words as parameters. -/
def constructWGen (M F : W) (reliefW samplesW : W → W) : W → W :=
  pairWith (Reg3.catF (constWord M) (Reg3.catF (histPartW reliefW) (srcPartW ∘ gradF samplesW)))
    (Reg3.spliceW ∘ pairWith (constWord F) (srcFacetsW ∘ gradF samplesW))

/-- **The registered `construct`.** -/
def constructWOf (reliefW samplesW : W → W) : W → W :=
  constructWGen (encodeList macroWs) (encodeList fixedFWs) reliefW samplesW

theorem constructWGen_apply (M F : W) (reliefW samplesW : W → W) (a : W) :
    constructWGen M F reliefW samplesW a=pairWords (M++(histPartW reliefW a++srcPartW (gradF samplesW a)))
      (Reg3.spliceW (pairWords F (srcFacetsW (gradF samplesW a)))) := by
  simp only [constructWGen,pairWith,Reg3.catF_spec,Function.comp_apply,constWord]

/-! ## PolyTime -/

theorem quadFW_polyTime {f1 f2 f3 f4 : W → W} (h1 : PolyTime f1) (h2 : PolyTime f2) (h3 : PolyTime f3)
    (h4 : PolyTime f4) : PolyTime (quadFW f1 f2 f3 f4) :=
  pairWith_polyTime _ _ h1 (pairWith_polyTime _ _ h2 (pairWith_polyTime _ _ h3 h4))

theorem mU_polyTime : PolyTime mU :=
  PolyTime.comp unaryClampW_polyTime
    (pairWith_polyTime _ _ (PolyTime.comp countW_polyTime secondWord_polyTime) secondWord_polyTime)

theorem prevW_polyTime : PolyTime prevW :=
  condWord_polyTime _ _ _ nonemptyWord_polyTime
    (PolyTime.comp (uPointW_polyTime _ _ _ _) (PolyTime.comp (budgetW_polyTime _ _)
      SectionE.RegisteredWordViews.tailWord_polyTime)) (constWord_polyTime _)

theorem constructWOf_polyTime (reliefW samplesW : W → W) (hr : PolyTime reliefW) (hs : PolyTime samplesW) :
    PolyTime (constructWOf reliefW samplesW) := by
  have hb : PolyTime baseUF := budgetW_polyTime _ _
  have hg : PolyTime (gradF samplesW) :=
    PolyTime.comp Reg3.gradW_polyTime (pairWith_polyTime _ _ (constWord_polyTime _) hs)
  have hgj1 : PolyTime (nthWord ∘ pairWith firstWord (Reg3.catF secondWord (constWord [true]))) :=
    PolyTime.comp nthWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime
      (Reg3.catF_polyTime _ _ secondWord_polyTime (constWord_polyTime _)))
  have hc := fun (f : W → W) (hf : PolyTime f) =>
    And.intro (PolyTime.comp (PolyTime.comp (pairWith_polyTime _ _ (constWord_polyTime (natBits 0)) polyTime_id)
      firstWord_polyTime) hf)
    (And.intro (PolyTime.comp (PolyTime.comp (pairWith_polyTime _ _ (constWord_polyTime (natBits 0)) polyTime_id)
      secondWord_polyTime) hf)
      (PolyTime.comp (PolyTime.comp (pairWith_polyTime _ _ (constWord_polyTime (natBits 0)) polyTime_id)
        sqnW_polyTime) hf))
  have hr1 : PolyTime rElem := by
    obtain ⟨a1,a2,a3⟩ := hc _ nthWord_polyTime
    obtain ⟨b1,b2,b3⟩ := hc _ hgj1
    refine Reg3.catF_polyTime _ _ (Reg3.listOf_polyTime _ ?_) (PolyTime.comp (mapWith_polyTime _ shiftInstrW_polyTime)
      (pairWith_polyTime _ _ (PolyTime.comp hb secondWord_polyTime) (constWord_polyTime _)))
    intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · exact a1
    · exact a2
    · exact a3
    · exact b1
    · exact b2
    · exact b3
  have hgm : PolyTime (nthWord ∘ pairWith (fun w => w) mU) :=
    PolyTime.comp nthWord_polyTime (pairWith_polyTime _ _ polyTime_id mU_polyTime)
  have hf1 : PolyTime finW := by
    obtain ⟨a1,a2,a3⟩ := hc _ hgm
    refine Reg3.catF_polyTime _ _ (Reg3.listOf_polyTime _ ?_) (PolyTime.comp (mapWith_polyTime _ shiftInstrW_polyTime)
      (pairWith_polyTime _ _ (PolyTime.comp hb mU_polyTime) (constWord_polyTime _)))
    intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact a1
    · exact a2
    · exact a3
  have hsrc : PolyTime srcPartW :=
    Reg3.catF_polyTime _ _ (PolyTime.comp flatW_polyTime (PolyTime.comp (mapWith_polyTime _ hr1)
      (pairWith_polyTime _ _ polyTime_id (PolyTime.comp rangeW_polyTime mU_polyTime)))) hf1
  have hhist : PolyTime (histPartW reliefW) :=
    show PolyTime (histPartOf reliefW (encodeList elemsH)) from PolyTime.comp flatW_polyTime (PolyTime.comp (mapWith_polyTime _ (pairWith_polyTime _ _
      (pairWith_polyTime _ _ (constWord_polyTime _) (PolyTime.comp nthWord_polyTime
        (pairWith_polyTime _ _ firstWord_polyTime (PolyTime.comp firstWord_polyTime secondWord_polyTime))))
      (PolyTime.comp secondWord_polyTime secondWord_polyTime))) (pairWith_polyTime _ _ hr (constWord_polyTime _)))
  have hq := fun (rs : List Nat) (a b c : Nat) => PolyTime.comp (uPointW_polyTime rs a b c) hb
  have hfe : PolyTime fElem := by
    refine Reg3.listOf_polyTime _ ?_
    intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl|rfl
    · exact quadFW_polyTime prevW_polyTime (constWord_polyTime _) (hq _ _ _ _) (hq _ _ _ _)
    · exact quadFW_polyTime (constWord_polyTime _) prevW_polyTime (hq _ _ _ _) (hq _ _ _ _)
  have hff : PolyTime finFW := by
    refine Reg3.listOf_polyTime _ ?_
    intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl
    exact quadFW_polyTime (constWord_polyTime _) (constWord_polyTime _) prevW_polyTime (hq _ _ _ _)
  have hsf : PolyTime srcFacetsW :=
    Reg3.catF_polyTime _ _ (PolyTime.comp flatW_polyTime (PolyTime.comp (mapWith_polyTime _
      (PolyTime.comp hfe secondWord_polyTime)) (pairWith_polyTime _ _ (constWord_polyTime _)
      (PolyTime.comp rangeW_polyTime mU_polyTime)))) (PolyTime.comp hff mU_polyTime)
  unfold constructWOf constructWGen
  exact pairWith_polyTime _ _ (Reg3.catF_polyTime _ _ (constWord_polyTime _)
      (Reg3.catF_polyTime _ _ hhist (PolyTime.comp hsrc hg)))
    (PolyTime.comp Reg3.spliceW_polyTime (pairWith_polyTime _ _ (constWord_polyTime _) (PolyTime.comp hsf hg)))

end ConvexUnfolding.SectionI.Reg
