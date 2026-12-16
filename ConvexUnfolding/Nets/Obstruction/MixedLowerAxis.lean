module
public import ConvexUnfolding.Nets.Obstruction.MixedLowerMassReserve
public import ConvexUnfolding.Nets.TheoremT.MixedRootAxisCertificate
public import ConvexUnfolding.Nets.TheoremT.MixedRootDirections
public import ConvexUnfolding.Nets.Tables.BeforeD2RootCandidateFaces
public import ConvexUnfolding.Nets.TheoremT.PortGeometry
public import ConvexUnfolding.Nets.TheoremT.S6

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Fixed oriented axes carried by faces 139 and 141. Each crosses the active
root and strictly separates the full interval of source ordinates.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.AffineNormalization ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SectionJ.Registered
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionJ
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.SourceSpokes
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionB.FiniteSchedule
noncomputable section

def lowerFace (r : Nat) := if r=0 then 139 else 141
def lowerK (r : Nat) : Fin 3 := if r=0 then 1 else 0

def fixedLeaf (r : Nat) : Triangle Rat := if r=0 then ⟨G4.pt 3,G4.pt 0,G4.pt 78⟩ else ⟨G4.pt 1,G4.pt 5,G4.pt 79⟩
def leafScale (r : Nat) := let E := fixedLeaf r; orient E.a E.b E.c/8

def leafWeights (r : Nat) := let E := fixedLeaf r; let d := lowerDirection r
  if r=0 then let w := dirWeights E.b E.c E.a d; (w.2.2,w.1,w.2.1) else dirWeights E.a E.b E.c d

def leafValue (r : Nat) (p : Point Rat) := rootSign r*leafScale r*det (lowerDirection r) (sub p (rootPoint r))

private theorem fixed_leaf_checks (r : Nat) (hr : r<2) :
    1/power 300≤leafScale r ∧ AdmW 4 (leafWeights r) ∧ corner (fixedLeaf r) (lowerK r)=rootPoint r ∧
    sub (carry (fixedLeaf r) (leafWeights r)) (rootPoint r)=smul (leafScale r) (lowerDirection r) ∧
    (∀ k : Fin 3, leafValue r (corner (fixedLeaf r) k)≤0) ∧
    1/power 500≤leafValue r (1/2,centerY) ∧ 1/power 500≤leafValue r (1/2,centerY*(1-1/1000000)) := by
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  all_goals refine ⟨?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals first | (unfold Bary; decide +kernel) | decide +kernel | (intro k; rcases CP.fin3 k with rfl|rfl|rfl <;> decide +kernel)

theorem lower_scale_paid (r : Nat) (hr : r<2) : 1/power 300≤leafScale r := (fixed_leaf_checks r hr).1

theorem fixed_leaf_physical (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference H x=some o) (e : W) (r : Nat) (hr : r<2) :
    nominalLayout (refP o) (srcN x) e (lowerFace r)=fixedLeaf r := by
  let N := srcN x
  let g := lowerFace r
  have hg : g<561 := by unfold g lowerFace; split <;> decide
  have f (k : Fin 3) : corner (nominalLayout (refP o) N e g) k=corner (fixedLeaf r) k := by
    rw [upper_nominal_corner _ _ _ g hg k,ConvexUnfolding.SectionK.RootCutGeometry.upper_face_unshifted N g hg]
    have g139 : SectionH.CountingExterior.ExteriorMesh.F0 139=(3,0,78) := by decide +kernel
    have g141 : SectionH.CountingExterior.ExteriorMesh.F0 141=(1,5,79) := by decide +kernel
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> rcases CP.fin3 k with rfl|rfl|rfl
    all_goals simp only [g,lowerFace,ite_true,show ¬(1:Nat)=0 by decide,ite_false,g139,g141,
      Labels.labelAt,fixedLeaf,corner]
    all_goals exact RG4.refP_pt H x src hx o href _ (by decide)
  exact triangle_eq_of_hinge_corners _ _ 0 1 (by decide) (f 0) (f 1) (f _)

theorem lower_column_margin (r : Nat) (hr : r<2) (N T L i : Nat) (hn : 0<N) (ht : 0<T) (hi : i≤N) :
    1/power 500≤leafValue r (1/2,literalSourceY N T L i) := by
  obtain ⟨_,_,_,_,_,lo,up⟩ := fixed_leaf_checks r hr
  let z := parameter N T L i
  obtain ⟨za,zb⟩ := parameter_bounds N T L i ht hi hn
  have hh := Rat.mul_le_mul_of_nonneg_left lo za
  have hl := Rat.mul_le_mul_of_nonneg_left up (show 0≤1-z by grind only)
  have lin : leafValue r (1/2,literalSourceY N T L i)=z*leafValue r (1/2,centerY)+(1-z)*leafValue r (1/2,centerY*(1-1/1000000)) := by
    rw [←parameter_ordinate]; unfold leafValue det sub z; grind only
  rw [lin]; dsimp only [z] at *; grind only

private theorem side_le_lower_margin (x : W) : sideGap x≤1/power 500 := by
  apply Rat.le_trans (show sideGap x≤1/power (rowGapExponent (coeffHeight x)+coeffHeight x+1854) from Std.min_le_right)
  exact one_div_anti _ _ (power_pos _) (power_mono _ _ (by omega))

private def unitTriangle : Triangle Rat := ⟨(0,0),(1,0),(0,1)⟩
private theorem unit_vector (v : Point Rat) : pullVector unitTriangle unitTriangle v=v := by
  have a : linearNormalize unitTriangle unitTriangle (1,0)=(1,0) := by decide +kernel
  have b : linearNormalize unitTriangle unitTriangle (0,1)=(0,1) := by decide +kernel
  unfold pullVector; rw [a,b]; apply Prod.ext <;> simp only [dot] <;> grind only

theorem lower_axis_certificate (x : W) (r : Nat) (hr : r<2) (L : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2)
    (f g : Nat) (k : Fin 3) (hE : L g=fixedLeaf r) (hk : corner (L f) k=rootPoint r)
    (cols : ∀ n : Fin 3, n≠k → 1/power 500≤leafValue r (corner (L f) n))
    (der : rowGap x≤leafScale r*(rootSign r*det (lowerDirection r) (sub (V f k) (V g (lowerK r))))) :
    FwdB.CertAny L V (AdmW 4) g f (sideGap x) (rowGap x) := by
  obtain ⟨_,adm,root,line,side,_,_⟩ := fixed_leaf_checks r hr
  have hs : Nondegenerate unitTriangle := by unfold Nondegenerate; decide +kernel
  have hg : RootGram unitTriangle unitTriangle := ⟨rfl,rfl,rfl⟩
  have hsg := (lower_root_constants r hr).2.2.2.2.1
  have scale (p : Q2) : rootSign r*det (smul (leafScale r) (lowerDirection r)) (sub p (rootPoint r))=leafValue r p := by
    unfold leafValue smul det; grind only
  apply framed_root_certificate unitTriangle unitTriangle hs hg L V g f (lowerK r) k (leafWeights r) adm
    (smul (leafScale r) (lowerDirection r)) (rootSign r) _ _ hsg
  · rw [hk,hE,root]
  · rw [unit_vector,hE,root,line]
  · intro n; rw [unit_vector,hE,root,scale]; exact side n
  · intro n hn; rw [unit_vector,hE,root,scale]; exact Rat.le_trans (side_le_lower_margin x) (cols n hn)
  · rw [unit_vector]; simp only [smul,det] at der ⊢; grind only

#print axioms lower_axis_certificate
end
end ConvexUnfolding.SectionK.MixedFaces
