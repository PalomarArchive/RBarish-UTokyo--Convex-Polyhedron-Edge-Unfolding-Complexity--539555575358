module
public import ConvexUnfolding.Nets.Tables.RootBaselinePolynomial
public import ConvexUnfolding.Nets.Tables.RootFixedStrain
public import ConvexUnfolding.Nets.Tables.RootHelperCurvature
public import ConvexUnfolding.Nets.Heights.Localise
public import ConvexUnfolding.Nets.Heights.WordPrograms
public import ConvexUnfolding.Nets.TheoremT.TableGeometry
public import ConvexUnfolding.Nets.Fibers.RefG4
public import ConvexUnfolding.Nets.Fibers.ScoreBase

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Curvature at the actual three baseline vertices

At these stars the profile perturbation vanishes. The three independent
box coordinates carry exactly the single selected baseline relief of the
star's center. The literal edge strain then identifies this curvature
with that of the first-order field in tree visit order.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootBaseline
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (F0)
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (vtab glob)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionI.ReliefSelection (baselineFactor baselineRelief)
open ConvexUnfolding.SectionJ.TheoremT (actual_footprint)
open ConvexUnfolding.SectionJ.Development (treeVertexField)
open ConvexUnfolding.SectionK.RootHelpers

private theorem select_height (c : Nat) (hc : c<3) (R : Nat → Rat) (p D B U a b d : Rat)
    (h0 : a*p*D=(if c=0 then U else 0)) (h1 : b*p*D=(if c=1 then U else 0))
    (h2 : d*p*D=(if c=2 then U else 0)) :
    (B+R 0*p*a+R 1*p*b+R 2*p*d)*D=B*D+R c*U := by
  have eqn : (B+R 0*p*a+R 1*p*b+R 2*p*d)*D=
      B*D+R 0*(a*p*D)+R 1*(b*p*D)+R 2*(d*p*D) := by grind
  rw [eqn,h0,h1,h2]
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> simp [Rat.add_zero]

private theorem actual_vertex (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    {c w : Nat} (hc : c<3) (h : coefficientCheck c w=true) :
    refP o (sourceShift (srcN x) w)=Fib.G4.pt w ∧
    refH o (sourceShift (srcN x) w)=baseHeight w+baselineRelief c (srcT x)*response c w := by
  unfold coefficientCheck at h
  obtain ⟨hw,hdm,hg,h0,h1,h2⟩ := _root_.of_decide_eq_true h
  refine ⟨(congrArg (refP o) (sourceShift_small _ _ hw)).trans (Fib.RG4.refP_pt H x src hx o ho _ hw),?_⟩
  obtain ⟨r,d,hr,hd,hp⟩ := Con.RefSem.refPoint_box_reference H x src hx o ho w (by omega)
  have hrec : fixedRecord w=r := by simp only [fixedRecord,List.getD_eq_getElem?_getD,hr,Option.getD_some]
  rw [hrec] at hdm hg h0 h1 h2
  have hh := hd.2
  have hd0 := hd.1
  rw [hdm,show (glob.dD:Rat)=65536 by rfl] at hh
  have dz : d=0 := by change d*65536≤0 at hh; grind
  unfold refH baseHeight
  rw [hp,hrec]
  change (r.pt glob _ _ _ _ _ d).z = (r.h0.val:Rat)*(1/(glob.dh:Rat))+_
  simp only [VRec.pt,Con.boxPoint,ReliefSelection.boxCoord,dz,hg,Rat.intCast_zero,
    Rat.mul_zero,Rat.add_zero]
  exact select_height c hc (fun q => baselineRelief q (srcT x)) _ _ _ _ _ _ _ h0 h1 h2

set_option maxRecDepth 12000 in
private theorem gram_faces (c : Nat) (hc : c<3) (P : Nat → Q2) (H : Nat → Rat) :
    gramCycle (fun q => gradient P H (F0 q)) (fixedPairs (Fib.L43.baseOf c))=
      starCurv P (faces c) H := by
  have tab : (List.range 3).all (fun i => (fixedPairs (Fib.L43.baseOf i)).isPerm (cycPairs (ring i)))=true := by
    decide +kernel
  have eqp := List.isPerm_iff.mp (List.all_eq_true.mp tab c (List.mem_range.mpr hc))
  rw [gramCycle_perm _ eqp]
  simp only [gramCycle,starCurv,curvB,faces,cycPairs_map,List.map_map,Function.comp_def]

noncomputable section

theorem actual_baseline_sum (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    (c : Nat) (hc : c<3) :
    gramCycle (upperGrad (refP o) (refH o) (srcN x)) (fixedPairs (Fib.L43.baseOf c)) =
      baselineRelief c (srcT x)*baselineRelief c (srcT x)/baselineFactor c := by
  change gramCycle (fun q => gradient (refP o ∘ sourceShift (srcN x)) (refH o ∘ sourceShift (srcN x)) (F0 q)) _ = _
  rw [gram_faces _ hc,←baseline_polynomial c hc]
  let P := refP o ∘ sourceShift (srcN x)
  let HH := refH o ∘ sourceShift (srcN x)
  let K := fun w => baseHeight w+baselineRelief c (srcT x)*response c w
  have eqg (f : Nat × Nat × Nat) (hf : f∈faces c) : gradient P HH f=gradient Fib.G4.pt K f := by
    have h (w : Nat) (hw : w∈[f.1,f.2.1,f.2.2]) := actual_vertex H x src hx o ho hc (baseline_vertex_check hc hf hw)
    obtain ⟨p0,h0⟩ := h f.1 (by simp)
    obtain ⟨p1,h1⟩ := h f.2.1 (by simp)
    obtain ⟨p2,h2⟩ := h f.2.2 (by simp)
    simp only [gradient,P,HH,K,Function.comp_def,p0,p1,p2,h0,h1,h2]
  change starCurv P (faces c) HH=starCurv Fib.G4.pt (faces c) K
  unfold starCurv curvB
  congr 2
  apply List.map_congr_left
  intro fg hfg
  obtain ⟨h1,h2⟩ := mem_cycPairs _ _ hfg
  rw [eqg _ h1,eqg _ h2]

theorem tree_baseline_curvature (H : W → Nat) (x mask : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    (c : Nat) (hc : c<3) (U : Nat → Fin 3 → Q2)
    (hs : UpperStrain (srcN x) (refP o) (refH o)
      (fun q => treeVertexField x mask U (ConvexUnfolding.SectionJ.TheoremT.exteriorTreeFace x mask q))) :
    Fib.Hol.kap (refP o) (treeVertexField x mask U)
      (fun a b => ConvexUnfolding.SectionJ.Labels.faceInTree x mask (Fib.DF.lfN (srcN x) a b))
      (Fib.L43.baseOf c) (Fib.DF.nbF (Fib.L43.baseOf c))=
      baselineRelief c (srcT x)*baselineRelief c (srcT x)/baselineFactor c := by
  have hbounds : 10≤Fib.L43.baseOf c ∧ Fib.L43.baseOf c<217 := by
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> decide +kernel
  rw [tree_fixed_gram x mask _ hbounds.1 hbounds.2 _ _ (actual_footprint H x src hx o ho) U hs]
  exact actual_baseline_sum H x src hx o ho c hc

theorem baseline_sum_positive (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    (c : Nat) (hc : c<3) :
    0<gramCycle (upperGrad (refP o) (refH o) (srcN x)) (fixedPairs (Fib.L43.baseOf c)) := by
  have hpos := (ReliefSelection.baseline_assertion c (srcT x) (ReliefSelection.Programs.srcT_pos hx)).1
  rw [actual_baseline_sum H x src hx o ho c hc,Rat.div_def]
  exact Rat.mul_pos (Rat.mul_pos hpos hpos) (Rat.inv_pos.mpr (Fib.SBase.baselineFactor_pos c))

theorem baseline_sum_score (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    (c : Nat) (hc : c<3) (e : Q2)
    (hD : 0<ConvexUnfolding.PlaneRigidity.dot e (ConvexUnfolding.PlaneRigidity.sub Fib.G4.O (Fib.G4.pt c))) :
    gramCycle (upperGrad (refP o) (refH o) (srcN x)) (fixedPairs (Fib.L43.baseOf c))*
        ConvexUnfolding.PlaneRigidity.dot e (ConvexUnfolding.PlaneRigidity.sub (Fib.G4.pt c) (Fib.G4.pt (Fib.L43.baseOf c))) ≤
      (ReliefSelection.nu*(ReliefSelection.baselineLoad c:Rat)+ReliefSelection.eta (srcT x))*
        ConvexUnfolding.PlaneRigidity.dot e (ConvexUnfolding.PlaneRigidity.sub Fib.G4.O (Fib.G4.pt c)) :=
  Fib.SBase.base_term c (by omega) (srcT x) _ (Fib.SBase.baselineRelief_sq _ _) _
    (actual_baseline_sum H x src hx o ho c hc) e hD

#print axioms tree_baseline_curvature
end
end ConvexUnfolding.SectionK.RootBaseline
