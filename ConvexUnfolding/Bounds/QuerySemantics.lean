module

public import ConvexUnfolding.Nets.Assembly.Classification
public import ConvexUnfolding.Bounds.FaceBound

/-! The particular registered query in both reductions, with its exact answer on every word. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

open Complexity MachineCounting CountingBridge
open TargetRuntime.BinaryArithmetic
open SectionI SectionI.Interface SectionJ.Assembly
open SectionH.Reduction.Programs SectionH.Reduction.Normalizer SectionH.Reduction.Geometry
open SectionH.CountingExterior SectionG.AllMaskCount
open Strong.GenericReduction

set_option maxRecDepth 4096

inductive Variant where
  | weak | strong
deriving DecidableEq

def targetLanguage : Variant → Language
  | .weak => BinaryTarget.language
  | .strong => Strong.StrongTarget.language

def targetCount : Variant → Word → Nat
  | .weak => BinaryTarget.count
  | .strong => Strong.StrongTarget.count

noncomputable def geometricQuery : Word → Word := queryW bodyProgram

noncomputable def exterior : Variant → Word → Word
  | .weak => weakExterior
  | .strong => strongExterior

noncomputable def geometricFactor (v : Variant) := factorW (normalizerW (exterior v) Kext)

theorem geometricQuery_polyTime : PolyTime geometricQuery := queryW_polyTime _ body_polyTime

theorem geometricFactor_polyTime (v : Variant) : PolyTime (geometricFactor v) :=
  by
    apply factorW_polyTime
    apply normalizerW_polyTime
    cases v
    · exact weakExterior_polyTime
    · exact strongExterior_polyTime

theorem geometricFactor_positive (v : Variant) (x : Word) : 0 < value (geometricFactor v x) :=
  factorW_pos _ x

private theorem count_on_body (chk : MaskAdapter.Mesh → Word → Bool) (extW : Word → Word)
    (test : Word → Word → Bool) (hd : ExtDecodes extW) (hc : CheckSpecG chk mesh test)
    (ua : UaSpecG chk mesh extW) (ha : H2aSpecG chk mesh) (hb : H2bSpecG chk mesh)
    (ub : UbSpec mesh extW test) (x : Word) (s : BinarySource.Source)
    (hx : BinarySource.parse x = some s) :
    countOf chk (bodyProgram x) = 2^(BinarySource.compileSource s).triples *
      value (normalizerW extW Kext x) * BinarySource.count x := by
  rw [countOf_of_parseMesh _ _ _ (body_parse _ _ hx), normalizerW_value]
  let L := { layoutOf x with nE := (mesh x).edges.length, nX := Kext }
  have hn := srcN_of_parse hx
  have hN := ExteriorCount.nSrc_pos x s hx
  apply all_mask_count x s L (chk (mesh x)) (test x) (extAccOf extW x) hx
  · simpa only [L, layoutOf, ExteriorCount.layout, Kext, hn] using ExteriorMesh.frame_incidence _ hN
  · have he := (body_valid x s hx).2.2
    simpa only [L, mesh, he, layoutOf, ExteriorCount.layout, Kext, hn] using ExteriorMesh.label_partition (3*(BinarySource.compileSource s).triples)
  · exact hc x s hx
  · intro e he
    have h := hd x s hx e he
    rw [hn] at h
    simpa only [L, layoutOf, ExteriorCount.layout, Kext, hn] using ExteriorDecode.decode_sound _ hN e h
  · exact ua x s hx
  · exact ha x s hx
  · exact hb x s hx
  · exact ub x s hx

private theorem valid_identity (v : Variant) (x : Word) (s : BinarySource.Source)
    (hx : BinarySource.parse x = some s) :
    targetCount v (bodyProgram x) = 2^(BinarySource.compileSource s).triples *
      value (normalizerW (exterior v) Kext x) * BinarySource.count x := by
  obtain ⟨hD,hA,hB⟩ := accepted_mask_inverse
  obtain ⟨hUb,hV,hE⟩ := accepted_forward_geometry
  have hUa := ua_of_no_zero_row SectionK.ReliefPackets.noZero_valid
  cases v with
  | weak =>
    simp only [targetCount, exterior, binary_count_eq]
    exact count_on_body MaskAdapter.check weakExterior geo weakExterior_decodes body_check
      (Fib.ua_of_parts _ _ _ body_edgeCount body_check hD hA hB hUa) hA hB
      (Fib.ub_of_forward _ _ _ body_check hUb) x s hx
  | strong =>
    simp only [targetCount, exterior, strong_count_eq]
    have ng := Strong.AsmMatch.ngForward_body height body_valid x1Observation x1Program Ext.asmW
      bodyProgram x1Observation_spec Ext.asmW_spec body_parse hUa
    have sf := Strong.PairClasses.strongForward_body height body_valid x1Observation x1Program Ext.asmW
      bodyProgram x1Observation_spec Ext.asmW_spec body_parse hUb hV hE
    exact count_on_body Strong.StrongTarget.check strongExterior (geoPlus mesh geo)
      strongExterior_decodes (checkSpec_strong_of_weak _ _ body_check)
      (Strong.Hyp.uaS_of_parts _ _ _ _ _ Ext.asmW_spec body_edgeCount body_check hD hA hB hUa ng)
      (h2aSpec_strong_of_weak _ hA) (h2bSpec_strong_of_weak _ hB)
      (Strong.Hyp.ubS_of_forward _ _ _ _ _ Ext.asmW_spec body_check hUb sf) x s hx

theorem named_count (v : Variant) (x : Word) :
    targetCount v (geometricQuery x) = value (geometricFactor v x) * BinarySource.count x := by
  unfold geometricQuery geometricFactor
  cases hx : BinarySource.parse x with
  | none =>
    rw [queryW_invalid _ _ hx, (BinarySource.malformed_zero x hx).1, Nat.mul_zero]
    cases v
    · exact countOf_false MaskAdapter.check
    · exact countOf_false Strong.StrongTarget.check
  | some s =>
    have pos : 0 < value (normalizerW (exterior v) Kext x) := by
      cases v
      · exact (SectionJ.Canonical.w_both_raw_normalizers_pos x s hx).1
      · exact (SectionJ.Canonical.w_both_raw_normalizers_pos x s hx).2
    rw [queryW_valid _ _ _ hx, valid_identity v x s hx, factorW_value_valid _ x s hx,
      Nat.max_eq_right pos]

theorem targetLanguage_iff (v : Variant) (x : Word) : targetLanguage v x ↔ 0 < targetCount v x := by
  cases v
  · exact (BinaryTarget.count_positive_iff _).symm
  · exact (Strong.StrongTarget.count_positive_iff _).symm

theorem targetLanguage_query_iff (v : Variant) (x : Word) :
    targetLanguage v (geometricQuery x) ↔ 0 < BinarySource.count x := by
  rw [targetLanguage_iff, named_count]
  constructor
  · intro h
    cases hn : BinarySource.count x with
    | zero => simp [hn] at h
    | succ n => exact Nat.zero_lt_succ _
  · exact Nat.mul_pos (geometricFactor_positive v x)

theorem recover_named_count (v : Variant) (x answer : Word)
    (h : value answer = targetCount v (geometricQuery x)) :
    Canonical (recoverWord (geometricFactor v) (pairWords x answer)) ∧
    value (recoverWord (geometricFactor v) (pairWords x answer)) = BinarySource.count x :=
  ⟨recoverWord_canonical _ _, recoverWord_exact _ _ _ _ (geometricFactor_positive _ _) (h.trans (named_count _ _))⟩

end ConvexUnfolding.FineGrained
