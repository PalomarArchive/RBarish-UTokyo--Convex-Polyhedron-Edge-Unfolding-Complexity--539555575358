module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFastData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Edge checks of the exterior atlas in natural-number arithmetic

`segTest u v w` decides `areaI u v w % 1048573 ≠ 0` for natural coordinates with natural-number
operations only: the two differences `v - u` are reduced modulo `1048573` once per segment
(`segA`, `segB`, `segC`), and `segTest_eq` proves the equivalence. `groupedEdgeN` is
`groupedEdge` (`ExteriorAtlasLinePackets`) with `segTest` in place of the integer area form, the
packed words, residues and ranks read from the literal tables `wordT`, `resT`, `rankT` and the edge
endpoints from `E0`; `groupedEdgeN_eq` proves it equal to `groupedEdge`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ExteriorAtlas

open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def segA (u v : Nat × Nat) : Nat := (v.1 + 1048573 - u.1 % 1048573) % 1048573
def segB (u v : Nat × Nat) : Nat := (v.2 + 1048573 - u.2 % 1048573) % 1048573
def segC (u v : Nat × Nat) : Nat := (segB u v * u.1 + (1048573 - segA u v) * u.2) % 1048573
def segTest (u v w : Nat × Nat) : Bool :=
  (segA u v * w.2 + (1048573 - segB u v) * w.1 + segC u v) % 1048573 != 0

theorem dvd_mod_zero {x : Int} (h : x % 1048573 = 0) : x = 1048573 * (x / 1048573) := by
  omega

theorem segTest_eq (u v w : Nat × Nat) :
    (areaI ((u.1 : Int), (u.2 : Int)) ((v.1 : Int), (v.2 : Int)) ((w.1 : Int), (w.2 : Int)) % 1048573 != 0)
      = segTest u v w := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  unfold segTest segC
  simp only [areaI]
  generalize hA : segA (u1, u2) (v1, v2) = A
  generalize hB : segB (u1, u2) (v1, v2) = B
  have hA1 : A < 1048573 := by rw [← hA]; unfold segA; omega
  have hB1 : B < 1048573 := by rw [← hB]; unfold segB; omega
  have eA := dvd_mod_zero (x := (A : Int) - ((v1 : Int) - u1)) (by rw [← hA]; unfold segA; omega)
  have eB := dvd_mod_zero (x := (B : Int) - ((v2 : Int) - u2)) (by rw [← hB]; unfold segB; omega)
  generalize ((A : Int) - ((v1 : Int) - u1)) / 1048573 = kA at eA
  generalize ((B : Int) - ((v2 : Int) - u2)) / 1048573 = kB at eB
  generalize hnA : 1048573 - A = nA
  generalize hnB : 1048573 - B = nB
  have enA : (nA : Int) = 1048573 - A := by omega
  have enB : (nB : Int) = 1048573 - B := by omega
  generalize hP : B * u1 + nA * u2 = P
  have eP : (P : Int) = (B : Int) * u1 + (nA : Int) * u2 := by rw [← hP]; simp only [Int.natCast_add, Int.natCast_mul]
  have eC := dvd_mod_zero (x := ((P % 1048573 : Nat) : Int) - (P : Int)) (by omega)
  generalize (((P % 1048573 : Nat) : Int) - (P : Int)) / 1048573 = kC at eC
  have eA' : (A : Int) = ((v1 : Int) - u1) + 1048573 * kA := by omega
  have eB' : (B : Int) = ((v2 : Int) - u2) + 1048573 * kB := by omega
  have eC' : ((P % 1048573 : Nat) : Int) = (P : Int) + 1048573 * kC := by omega
  have key : ((A * w2 + nB * w1 + P % 1048573 : Nat) : Int) =
      (((v1:Int) - u1) * ((w2:Int) - u2) - ((v2:Int) - u2) * ((w1:Int) - u1)) +
        1048573 * (kA * w2 + (w1 - kB * w1) + kC + kB * u1 + (u2 - kA * u2)) := by
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [eC', eP, enA, enB, eA', eB']
    grind
  have hmod : ((A * w2 + nB * w1 + P % 1048573) % 1048573 : Nat) = 0 ↔
      (((v1:Int) - u1) * ((w2:Int) - u2) - ((v2:Int) - u2) * ((w1:Int) - u1)) % 1048573 = 0 := by
    generalize hX : (((v1:Int) - u1) * ((w2:Int) - u2) - ((v2:Int) - u2) * ((w1:Int) - u1)) = X at key
    generalize A * w2 + nB * w1 + P % 1048573 = N at key
    generalize kA * w2 + (w1 - kB * w1) + kC + kB * u1 + (u2 - kA * u2) = K at key
    omega
  simp only [bne, Bool.not_eq_eq_eq_not, Bool.not_not]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact hmod.symm

def resN (i : Nat) : Nat × Nat := if i < 4004 then FastTable.get (0,0) resT i else resRaw i

theorem resN_eq : resN = resRaw := FastTable.tab_eq _ _ _ _ resT_ok

def rankN (k : Nat) : Nat := if k < 6307 then FastTable.get 0 rankT k else rankRaw k

theorem rankN_eq : rankN = rankRaw := FastTable.tab_eq _ _ _ _ rankT_ok

def wordN (m : Nat) : Nat := if m < 256 then FastTable.get 0 wordT m else atlasWord m

theorem wordN_eq : wordN = atlasWord := FastTable.tab_eq _ _ _ _ wordT_ok

/-- The two residues packed in the low 53 bits of `w`. -/
def packedN (w : Nat) : Nat × Nat :=
  let a := w % 2^53
  ((a >>> 13) % 1048576, a >>> 33)

def inWordN (u v : Nat × Nat) (len w : Nat) : Bool := match len with
  | 0 => true
  | n+1 => segTest u v (packedN w) && inWordN u v n (w >>> 53)

theorem inWordN_eq (u v : Nat × Nat) : ∀ (len w : Nat), inWordN u v len w =
    inWord ((u.2 : Int) - v.2) ((v.1 : Int) - u.1)
      (-(((u.2 : Int) - v.2) * u.1 + ((v.1 : Int) - u.1) * u.2)) len w
  | 0, _ => rfl
  | n+1, w => by
    simp only [inWordN, inWord]
    rw [inWordN_eq u v n (w >>> 53), ← segTest_eq]
    have h : areaForm ((u.2 : Int) - v.2) ((v.1 : Int) - u.1)
        (-(((u.2 : Int) - v.2) * u.1 + ((v.1 : Int) - u.1) * u.2)) (packedLocation w) =
        areaI ((u.1 : Int), (u.2 : Int)) ((v.1 : Int), (v.2 : Int))
          (((packedN w).1 : Int), ((packedN w).2 : Int)) := by
      simp only [areaForm, areaI, packedLocation, packedN]
      grind
    rw [h]

def wordChunkN (lo hi m : Nat) (u v : Nat × Nat) : Bool :=
  let first := max (16*m) lo
  let stop := min (16*m+16) hi
  inWordN u v (stop-first) ((wordN m) >>> (53*(first-16*m)))

def groupedSegmentN (a b : Nat) : Bool :=
  let lo := min a b
  let hi := max a b
  let u := resN lo
  let v := resN hi
  (List.range' ((lo+1)/16) ((hi+15)/16-(lo+1)/16)).all (fun m => wordChunkN (lo+1) hi m u v)

theorem groupedSegmentN_eq : groupedSegmentN = groupedSegment := by
  funext a b
  unfold groupedSegmentN groupedSegment wordInterval
  simp only [resN_eq]
  congr 1
  funext m
  unfold wordChunkN wordChunk
  rw [wordN_eq, inWordN_eq]
  rfl

def groupedEdgeN (j z : Nat) : Bool :=
  let e := E0 z
  if slotValid j e.1 && slotValid j e.2 && !(j==5 && e==(7,8)) then
    groupedSegmentN (rankN (901*j+e.1)) (rankN (901*j+e.2))
  else true

theorem groupedEdgeN_eq : groupedEdgeN = groupedEdge := by
  funext j z
  unfold groupedEdgeN groupedEdge rankAt
  rw [lkE, rankN_eq, groupedSegmentN_eq]
  rfl

end ConvexUnfolding.SectionK.ExteriorAtlas
