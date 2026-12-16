module
public import ConvexUnfolding.Nets.Unfoldings.SourceVertexFan
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeActual

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The two faces at a single level form a fan

The first rung is retained. At later levels a missing rung still leaves
a path through the sectors at its upper endpoint.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.SourcePatchDual

theorem equal_level_fan (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (i : Nat) (hi : i<srcN x) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let fi := Labels.faceInTree x M
    FwdB2.FanT (Labels.mesh x) M (fi (2*i)) (fi (2*i+1)) := by
  intro N M fi
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  obtain ⟨ss,hlen,hN,hw⟩ := actual_forward_word x src e σ β hf
  cases i with
  | zero =>
    have he := read_block ss β hlen 0 0 (by omega) (by decide)
    change bit (srcWord ss β) 0=_ at he
    have hbit : bit (BE.SW N M) 0=true := by
      rw [hw,he]
      cases ss.getD 0 false <;> cases β.getD 0 false <;> rfl
    have he : forwardArc (sectorBit (BE.SW N M) N 0) 0 1=true := by
      change (sectorBit (BE.SW N M) N 0 0 && true)=true
      simp only [Bool.and_true]; exact hbit
    have h := sector_fan x src hf.1 M route 0 hi 0 1 (Or.inl he)
    simpa [sectorFace,sideFace,hi,N] using h
  | succ j =>
    have h := sector_cases ss β hlen N j hN (by omega) 3 2
    have path : forwardArc (sectorBit (BE.SW N M) N j) 3 2=true ∨
        forwardArc (sectorBit (BE.SW N M) N j) 2 3=true := by
      rw [hw]
      rcases h with h|h|⟨z,_,_,hz⟩
      · exact Or.inl h
      · exact Or.inr h
      · change 3=z.val ∨ 2=z.val at hz; omega
    have h := sector_fan x src hf.1 M route j (by omega) 3 2 path
    change FwdB2.FanT (Labels.mesh x) M (fi (sideFace N 0 (j+1))) (fi (sideFace N 1 (j+1))) at h
    change j+1<N at hi
    simpa only [sideFace,hi,ite_true,Nat.add_zero] using h

#print axioms equal_level_fan
end ConvexUnfolding.SectionK.SourceSpokes
