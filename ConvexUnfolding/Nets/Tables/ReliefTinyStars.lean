module
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck00
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck01
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck02
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck03
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck04
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck05
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck06
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck07
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck08
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck09
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck10
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck11
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck12
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck13
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck14
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck15
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck16
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck17
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck18
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck19
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck20
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck21
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck22
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarCheck23

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
theorem slope_check (q : Nat) (hq : q<1797) : slopeCheck q=true := by
  have useChunk (a n : Nat) (h : slopeChunk a n=true) (hl : a≤q) (hu : q<a+n) :=
    List.all_eq_true.mp h q (List.mem_range'_1.mpr ⟨hl,hu⟩)
  by_cases h900 : q<900
  ·
    by_cases h450 : q<450
    ·
      by_cases h225 : q<225
      ·
        by_cases h105 : q<105
        ·
          by_cases h45 : q<45
          ·
            by_cases h15 : q<15
            ·
              exact useChunk 0 15 sc0 (by omega) (by omega)
            ·
              by_cases h30 : q<30
              ·
                exact useChunk 15 15 sc15 (by omega) (by omega)
              ·
                exact useChunk 30 15 sc30 (by omega) (by omega)
          ·
            by_cases h75 : q<75
            ·
              by_cases h60 : q<60
              ·
                exact useChunk 45 15 sc45 (by omega) (by omega)
              ·
                exact useChunk 60 15 sc60 (by omega) (by omega)
            ·
              by_cases h90 : q<90
              ·
                exact useChunk 75 15 sc75 (by omega) (by omega)
              ·
                exact useChunk 90 15 sc90 (by omega) (by omega)
        ·
          by_cases h165 : q<165
          ·
            by_cases h135 : q<135
            ·
              by_cases h120 : q<120
              ·
                exact useChunk 105 15 sc105 (by omega) (by omega)
              ·
                exact useChunk 120 15 sc120 (by omega) (by omega)
            ·
              by_cases h150 : q<150
              ·
                exact useChunk 135 15 sc135 (by omega) (by omega)
              ·
                exact useChunk 150 15 sc150 (by omega) (by omega)
          ·
            by_cases h195 : q<195
            ·
              by_cases h180 : q<180
              ·
                exact useChunk 165 15 sc165 (by omega) (by omega)
              ·
                exact useChunk 180 15 sc180 (by omega) (by omega)
            ·
              by_cases h210 : q<210
              ·
                exact useChunk 195 15 sc195 (by omega) (by omega)
              ·
                exact useChunk 210 15 sc210 (by omega) (by omega)
      ·
        by_cases h330 : q<330
        ·
          by_cases h270 : q<270
          ·
            by_cases h240 : q<240
            ·
              exact useChunk 225 15 sc225 (by omega) (by omega)
            ·
              by_cases h255 : q<255
              ·
                exact useChunk 240 15 sc240 (by omega) (by omega)
              ·
                exact useChunk 255 15 sc255 (by omega) (by omega)
          ·
            by_cases h300 : q<300
            ·
              by_cases h285 : q<285
              ·
                exact useChunk 270 15 sc270 (by omega) (by omega)
              ·
                exact useChunk 285 15 sc285 (by omega) (by omega)
            ·
              by_cases h315 : q<315
              ·
                exact useChunk 300 15 sc300 (by omega) (by omega)
              ·
                exact useChunk 315 15 sc315 (by omega) (by omega)
        ·
          by_cases h390 : q<390
          ·
            by_cases h360 : q<360
            ·
              by_cases h345 : q<345
              ·
                exact useChunk 330 15 sc330 (by omega) (by omega)
              ·
                exact useChunk 345 15 sc345 (by omega) (by omega)
            ·
              by_cases h375 : q<375
              ·
                exact useChunk 360 15 sc360 (by omega) (by omega)
              ·
                exact useChunk 375 15 sc375 (by omega) (by omega)
          ·
            by_cases h420 : q<420
            ·
              by_cases h405 : q<405
              ·
                exact useChunk 390 15 sc390 (by omega) (by omega)
              ·
                exact useChunk 405 15 sc405 (by omega) (by omega)
            ·
              by_cases h435 : q<435
              ·
                exact useChunk 420 15 sc420 (by omega) (by omega)
              ·
                exact useChunk 435 15 sc435 (by omega) (by omega)
    ·
      by_cases h675 : q<675
      ·
        by_cases h555 : q<555
        ·
          by_cases h495 : q<495
          ·
            by_cases h465 : q<465
            ·
              exact useChunk 450 15 sc450 (by omega) (by omega)
            ·
              by_cases h480 : q<480
              ·
                exact useChunk 465 15 sc465 (by omega) (by omega)
              ·
                exact useChunk 480 15 sc480 (by omega) (by omega)
          ·
            by_cases h525 : q<525
            ·
              by_cases h510 : q<510
              ·
                exact useChunk 495 15 sc495 (by omega) (by omega)
              ·
                exact useChunk 510 15 sc510 (by omega) (by omega)
            ·
              by_cases h540 : q<540
              ·
                exact useChunk 525 15 sc525 (by omega) (by omega)
              ·
                exact useChunk 540 15 sc540 (by omega) (by omega)
        ·
          by_cases h615 : q<615
          ·
            by_cases h585 : q<585
            ·
              by_cases h570 : q<570
              ·
                exact useChunk 555 15 sc555 (by omega) (by omega)
              ·
                exact useChunk 570 15 sc570 (by omega) (by omega)
            ·
              by_cases h600 : q<600
              ·
                exact useChunk 585 15 sc585 (by omega) (by omega)
              ·
                exact useChunk 600 15 sc600 (by omega) (by omega)
          ·
            by_cases h645 : q<645
            ·
              by_cases h630 : q<630
              ·
                exact useChunk 615 15 sc615 (by omega) (by omega)
              ·
                exact useChunk 630 15 sc630 (by omega) (by omega)
            ·
              by_cases h660 : q<660
              ·
                exact useChunk 645 15 sc645 (by omega) (by omega)
              ·
                exact useChunk 660 15 sc660 (by omega) (by omega)
      ·
        by_cases h780 : q<780
        ·
          by_cases h720 : q<720
          ·
            by_cases h690 : q<690
            ·
              exact useChunk 675 15 sc675 (by omega) (by omega)
            ·
              by_cases h705 : q<705
              ·
                exact useChunk 690 15 sc690 (by omega) (by omega)
              ·
                exact useChunk 705 15 sc705 (by omega) (by omega)
          ·
            by_cases h750 : q<750
            ·
              by_cases h735 : q<735
              ·
                exact useChunk 720 15 sc720 (by omega) (by omega)
              ·
                exact useChunk 735 15 sc735 (by omega) (by omega)
            ·
              by_cases h765 : q<765
              ·
                exact useChunk 750 15 sc750 (by omega) (by omega)
              ·
                exact useChunk 765 15 sc765 (by omega) (by omega)
        ·
          by_cases h840 : q<840
          ·
            by_cases h810 : q<810
            ·
              by_cases h795 : q<795
              ·
                exact useChunk 780 15 sc780 (by omega) (by omega)
              ·
                exact useChunk 795 15 sc795 (by omega) (by omega)
            ·
              by_cases h825 : q<825
              ·
                exact useChunk 810 15 sc810 (by omega) (by omega)
              ·
                exact useChunk 825 15 sc825 (by omega) (by omega)
          ·
            by_cases h870 : q<870
            ·
              by_cases h855 : q<855
              ·
                exact useChunk 840 15 sc840 (by omega) (by omega)
              ·
                exact useChunk 855 15 sc855 (by omega) (by omega)
            ·
              by_cases h885 : q<885
              ·
                exact useChunk 870 15 sc870 (by omega) (by omega)
              ·
                exact useChunk 885 15 sc885 (by omega) (by omega)
  ·
    by_cases h1350 : q<1350
    ·
      by_cases h1125 : q<1125
      ·
        by_cases h1005 : q<1005
        ·
          by_cases h945 : q<945
          ·
            by_cases h915 : q<915
            ·
              exact useChunk 900 15 sc900 (by omega) (by omega)
            ·
              by_cases h930 : q<930
              ·
                exact useChunk 915 15 sc915 (by omega) (by omega)
              ·
                exact useChunk 930 15 sc930 (by omega) (by omega)
          ·
            by_cases h975 : q<975
            ·
              by_cases h960 : q<960
              ·
                exact useChunk 945 15 sc945 (by omega) (by omega)
              ·
                exact useChunk 960 15 sc960 (by omega) (by omega)
            ·
              by_cases h990 : q<990
              ·
                exact useChunk 975 15 sc975 (by omega) (by omega)
              ·
                exact useChunk 990 15 sc990 (by omega) (by omega)
        ·
          by_cases h1065 : q<1065
          ·
            by_cases h1035 : q<1035
            ·
              by_cases h1020 : q<1020
              ·
                exact useChunk 1005 15 sc1005 (by omega) (by omega)
              ·
                exact useChunk 1020 15 sc1020 (by omega) (by omega)
            ·
              by_cases h1050 : q<1050
              ·
                exact useChunk 1035 15 sc1035 (by omega) (by omega)
              ·
                exact useChunk 1050 15 sc1050 (by omega) (by omega)
          ·
            by_cases h1095 : q<1095
            ·
              by_cases h1080 : q<1080
              ·
                exact useChunk 1065 15 sc1065 (by omega) (by omega)
              ·
                exact useChunk 1080 15 sc1080 (by omega) (by omega)
            ·
              by_cases h1110 : q<1110
              ·
                exact useChunk 1095 15 sc1095 (by omega) (by omega)
              ·
                exact useChunk 1110 15 sc1110 (by omega) (by omega)
      ·
        by_cases h1230 : q<1230
        ·
          by_cases h1170 : q<1170
          ·
            by_cases h1140 : q<1140
            ·
              exact useChunk 1125 15 sc1125 (by omega) (by omega)
            ·
              by_cases h1155 : q<1155
              ·
                exact useChunk 1140 15 sc1140 (by omega) (by omega)
              ·
                exact useChunk 1155 15 sc1155 (by omega) (by omega)
          ·
            by_cases h1200 : q<1200
            ·
              by_cases h1185 : q<1185
              ·
                exact useChunk 1170 15 sc1170 (by omega) (by omega)
              ·
                exact useChunk 1185 15 sc1185 (by omega) (by omega)
            ·
              by_cases h1215 : q<1215
              ·
                exact useChunk 1200 15 sc1200 (by omega) (by omega)
              ·
                exact useChunk 1215 15 sc1215 (by omega) (by omega)
        ·
          by_cases h1290 : q<1290
          ·
            by_cases h1260 : q<1260
            ·
              by_cases h1245 : q<1245
              ·
                exact useChunk 1230 15 sc1230 (by omega) (by omega)
              ·
                exact useChunk 1245 15 sc1245 (by omega) (by omega)
            ·
              by_cases h1275 : q<1275
              ·
                exact useChunk 1260 15 sc1260 (by omega) (by omega)
              ·
                exact useChunk 1275 15 sc1275 (by omega) (by omega)
          ·
            by_cases h1320 : q<1320
            ·
              by_cases h1305 : q<1305
              ·
                exact useChunk 1290 15 sc1290 (by omega) (by omega)
              ·
                exact useChunk 1305 15 sc1305 (by omega) (by omega)
            ·
              by_cases h1335 : q<1335
              ·
                exact useChunk 1320 15 sc1320 (by omega) (by omega)
              ·
                exact useChunk 1335 15 sc1335 (by omega) (by omega)
    ·
      by_cases h1575 : q<1575
      ·
        by_cases h1455 : q<1455
        ·
          by_cases h1395 : q<1395
          ·
            by_cases h1365 : q<1365
            ·
              exact useChunk 1350 15 sc1350 (by omega) (by omega)
            ·
              by_cases h1380 : q<1380
              ·
                exact useChunk 1365 15 sc1365 (by omega) (by omega)
              ·
                exact useChunk 1380 15 sc1380 (by omega) (by omega)
          ·
            by_cases h1425 : q<1425
            ·
              by_cases h1410 : q<1410
              ·
                exact useChunk 1395 15 sc1395 (by omega) (by omega)
              ·
                exact useChunk 1410 15 sc1410 (by omega) (by omega)
            ·
              by_cases h1440 : q<1440
              ·
                exact useChunk 1425 15 sc1425 (by omega) (by omega)
              ·
                exact useChunk 1440 15 sc1440 (by omega) (by omega)
        ·
          by_cases h1515 : q<1515
          ·
            by_cases h1485 : q<1485
            ·
              by_cases h1470 : q<1470
              ·
                exact useChunk 1455 15 sc1455 (by omega) (by omega)
              ·
                exact useChunk 1470 15 sc1470 (by omega) (by omega)
            ·
              by_cases h1500 : q<1500
              ·
                exact useChunk 1485 15 sc1485 (by omega) (by omega)
              ·
                exact useChunk 1500 15 sc1500 (by omega) (by omega)
          ·
            by_cases h1545 : q<1545
            ·
              by_cases h1530 : q<1530
              ·
                exact useChunk 1515 15 sc1515 (by omega) (by omega)
              ·
                exact useChunk 1530 15 sc1530 (by omega) (by omega)
            ·
              by_cases h1560 : q<1560
              ·
                exact useChunk 1545 15 sc1545 (by omega) (by omega)
              ·
                exact useChunk 1560 15 sc1560 (by omega) (by omega)
      ·
        by_cases h1680 : q<1680
        ·
          by_cases h1620 : q<1620
          ·
            by_cases h1590 : q<1590
            ·
              exact useChunk 1575 15 sc1575 (by omega) (by omega)
            ·
              by_cases h1605 : q<1605
              ·
                exact useChunk 1590 15 sc1590 (by omega) (by omega)
              ·
                exact useChunk 1605 15 sc1605 (by omega) (by omega)
          ·
            by_cases h1650 : q<1650
            ·
              by_cases h1635 : q<1635
              ·
                exact useChunk 1620 15 sc1620 (by omega) (by omega)
              ·
                exact useChunk 1635 15 sc1635 (by omega) (by omega)
            ·
              by_cases h1665 : q<1665
              ·
                exact useChunk 1650 15 sc1650 (by omega) (by omega)
              ·
                exact useChunk 1665 15 sc1665 (by omega) (by omega)
        ·
          by_cases h1740 : q<1740
          ·
            by_cases h1710 : q<1710
            ·
              by_cases h1695 : q<1695
              ·
                exact useChunk 1680 15 sc1680 (by omega) (by omega)
              ·
                exact useChunk 1695 15 sc1695 (by omega) (by omega)
            ·
              by_cases h1725 : q<1725
              ·
                exact useChunk 1710 15 sc1710 (by omega) (by omega)
              ·
                exact useChunk 1725 15 sc1725 (by omega) (by omega)
          ·
            by_cases h1770 : q<1770
            ·
              by_cases h1755 : q<1755
              ·
                exact useChunk 1740 15 sc1740 (by omega) (by omega)
              ·
                exact useChunk 1755 15 sc1755 (by omega) (by omega)
            ·
              by_cases h1785 : q<1785
              ·
                exact useChunk 1770 15 sc1770 (by omega) (by omega)
              ·
                exact useChunk 1785 12 sc1785 (by omega) (by omega)

#print axioms slope_check
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
