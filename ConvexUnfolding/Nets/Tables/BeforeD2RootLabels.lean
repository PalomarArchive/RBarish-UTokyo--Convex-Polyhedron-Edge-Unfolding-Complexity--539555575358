module
public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Connectivity of the fixed primal labels

Each entry is the index of a literal exterior edge ending at its assigned
vertex, numbered 1 through 900. The check reads both endpoints from the
existing CE table, proves the index in range, and requires its first endpoint
to be smaller. Each of the twenty checks has 45 rows.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData

private def parentIndices : List (List Nat) := [
  [0,1,2,3,15,16,26,27,4,5,6,51,52,7,8,9,55,56,57,117,118,119,120,400,450,121,122,123,453,410,411,412,58,59,415,10,11,426,427,428,429,430,431,432,60],
  [61,435,454,455,456,124,125,459,401,402,403,126,127,406,473,474,475,460,461,478,128,129,494,495,496,497,498,499,500,462,463,503,12,17,18,19,188,189,20,21,22,192,131,132,133],
  [134,135,136,568,618,137,138,139,621,578,579,580,195,196,583,23,24,594,595,596,597,598,599,600,197,198,603,622,623,624,140,141,627,569,570,571,142,143,574,641,642,643,628,629,646],
  [144,145,662,663,664,665,666,667,668,630,631,671,29,30,310,311,312,313,314,384,315,31,32,33,34,35,36,736,786,37,38,39,789,746,747,748,318,319,751,385,386,762,763,764,765],
  [766,767,768,320,321,771,790,791,792,40,41,795,737,738,739,42,43,742,809,810,811,796,797,814,44,45,830,831,832,833,834,835,836,798,799,839,63,323,324,325,326,327,391,328,64],
  [65,66,67,68,69,904,954,70,71,72,957,914,915,916,331,332,919,392,393,930,931,932,933,934,935,936,333,334,939,958,959,960,73,74,963,905,906,907,75,76,910,977,978,979,964],
  [965,982,77,78,998,999,1000,1001,1002,1003,1004,966,967,1007,79,147,233,80,81,149,150,151,152,153,1073,154,82,83,84,85,86,87,1191,1241,88,89,90,1244,1201,1202,1203,157,158,1206,1074],
  [1075,1217,1218,1219,1220,1221,1222,1223,159,160,1226,1245,1246,1247,91,92,1250,1192,1193,1194,93,94,1197,1264,1265,1266,1251,1252,1269,95,96,1285,1286,1287,1288,1289,1290,1291,1253,1254,1294,161,162,1095,1096],
  [163,164,165,1099,1077,1078,1079,1080,1081,1082,1359,1409,1083,1084,1085,1412,1369,1370,1371,1102,1103,1374,166,167,1385,1386,1387,1388,1389,1390,1391,1104,1105,1394,1413,1414,1415,1086,1087,1418,1360,1361,1362,1088,1089],
  [1365,1432,1433,1434,1419,1420,1437,1090,1091,1453,1454,1455,1456,1457,1458,1459,1421,1422,1462,200,235,236,237,238,239,1110,240,201,202,203,204,205,206,1527,1577,207,208,209,1580,1537,1538,1539,243,244,1542],
  [1111,1112,1553,1554,1555,1556,1557,1558,1559,245,246,1562,1581,1582,1583,210,211,1586,1528,1529,1530,212,213,1533,1600,1601,1602,1587,1588,1605,214,215,1621,1622,1623,1624,1625,1626,1627,1589,1590,1630,168,217,218],
  [219,220,221,1117,222,169,170,171,172,173,174,1695,1745,175,176,177,1748,1705,1706,1707,225,226,1710,1118,1119,1721,1722,1723,1724,1725,1726,1727,227,228,1730,1749,1750,1751,178,179,1754,1696,1697,1698,180],
  [181,1701,1768,1769,1770,1755,1756,1773,182,183,1789,1790,1791,1792,1793,1794,1795,1757,1758,1798,247,1121,1130,1131,1122,1123,1124,1134,248,249,250,251,252,253,1863,1913,254,255,256,1916,1873,1874,1875,1137,1138],
  [1878,1125,1126,1889,1890,1891,1892,1893,1894,1895,1139,1140,1898,1917,1918,1919,257,258,1922,1864,1865,1866,259,260,1869,1936,1937,1938,1923,1924,1941,261,262,1957,1958,1959,1960,1961,1962,1963,1925,1926,1966,279,280],
  [281,282,283,284,1145,285,286,287,340,341,342,343,2031,2081,344,345,346,2084,2041,2042,2043,288,289,2046,1146,1147,2057,2058,2059,2060,2061,2062,2063,290,291,2066,2085,2086,2087,347,348,2090,2032,2033,2034],
  [349,350,2037,2104,2105,2106,2091,2092,2109,351,352,2125,2126,2127,2128,2129,2130,2131,2093,2094,2134,263,264,265,266,267,268,1152,269,270,271,295,296,297,298,2199,2249,299,300,301,2252,2209,2210,2211,272],
  [273,2214,1153,1154,2225,2226,2227,2228,2229,2230,2231,274,275,2234,2253,2254,2255,302,303,2258,2200,2201,2202,304,305,2205,2272,2273,2274,2259,2260,2277,306,307,2293,2294,2295,2296,2297,2298,2299,2261,2262,2302,353],
  [354,355,356,357,358,1175,359,360,361,1158,1159,1160,1161,2367,2417,1162,1163,1164,2420,2377,2378,2379,362,363,2382,1176,1177,2393,2394,2395,2396,2397,2398,2399,364,365,2402,2421,2422,2423,1165,1166,2426,2368,2369],
  [2370,1167,1168,2373,2440,2441,2442,2427,2428,2445,1169,1170,2461,2462,2463,2464,2465,2466,2467,2429,2430,2470,97,367,368,369,370,371,1182,372,98,99,100,101,102,103,2535,2585,104,105,106,2588,2545,2546,2547],
  [375,376,2550,1183,1184,2561,2562,2563,2564,2565,2566,2567,377,378,2570,2589,2590,2591,107,108,2594,2536,2537,2538,109,110,2541,2608,2609,2610,2595,2596,2613,111,112,2629,2630,2631,2632,2633,2634,2635,2597,2598,2638]]

private def parentChunk (b : Nat) : Bool :=
  (List.range 45).all fun i =>
    let k := (parentIndices.getD b []).getD i 2697
    let e := lk 64 CE (0,0) k
    decide (k < 2697) && decide (e.1 < e.2) && decide (e.2 = 45*b+i+1)

private theorem chunk00 : parentChunk 0 = true := by decide +kernel
private theorem chunk01 : parentChunk 1 = true := by decide +kernel
private theorem chunk02 : parentChunk 2 = true := by decide +kernel
private theorem chunk03 : parentChunk 3 = true := by decide +kernel
private theorem chunk04 : parentChunk 4 = true := by decide +kernel
private theorem chunk05 : parentChunk 5 = true := by decide +kernel
private theorem chunk06 : parentChunk 6 = true := by decide +kernel
private theorem chunk07 : parentChunk 7 = true := by decide +kernel
private theorem chunk08 : parentChunk 8 = true := by decide +kernel
private theorem chunk09 : parentChunk 9 = true := by decide +kernel
private theorem chunk10 : parentChunk 10 = true := by decide +kernel
private theorem chunk11 : parentChunk 11 = true := by decide +kernel
private theorem chunk12 : parentChunk 12 = true := by decide +kernel
private theorem chunk13 : parentChunk 13 = true := by decide +kernel
private theorem chunk14 : parentChunk 14 = true := by decide +kernel
private theorem chunk15 : parentChunk 15 = true := by decide +kernel
private theorem chunk16 : parentChunk 16 = true := by decide +kernel
private theorem chunk17 : parentChunk 17 = true := by decide +kernel
private theorem chunk18 : parentChunk 18 = true := by decide +kernel
private theorem chunk19 : parentChunk 19 = true := by decide +kernel

/-- Every nonzero fixed vertex has an incident edge with smaller first endpoint. -/
theorem fixed_vertex_parent (v : Nat) (hv : 0 < v) (hbound : v < 901) :
    ∃ u, u < v ∧ (u,v) ∈ extEdgesLit := by
  let b := (v-1)/45
  let i := (v-1)%45
  have hb : b < 20 := by dsimp [b]; omega
  have hi : i < 45 := Nat.mod_lt _ (by decide)
  have hall : parentChunk b = true := by
    have casesB : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 ∨ b=19 := by omega
    rcases casesB with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact h.symm ▸ chunk00
    · exact h.symm ▸ chunk01
    · exact h.symm ▸ chunk02
    · exact h.symm ▸ chunk03
    · exact h.symm ▸ chunk04
    · exact h.symm ▸ chunk05
    · exact h.symm ▸ chunk06
    · exact h.symm ▸ chunk07
    · exact h.symm ▸ chunk08
    · exact h.symm ▸ chunk09
    · exact h.symm ▸ chunk10
    · exact h.symm ▸ chunk11
    · exact h.symm ▸ chunk12
    · exact h.symm ▸ chunk13
    · exact h.symm ▸ chunk14
    · exact h.symm ▸ chunk15
    · exact h.symm ▸ chunk16
    · exact h.symm ▸ chunk17
    · exact h.symm ▸ chunk18
    · exact h.symm ▸ chunk19

  let k := (parentIndices.getD b []).getD i 2697
  have row := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  change ((decide (k < 2697) && decide ((lk 64 CE (0,0) k).1 < (lk 64 CE (0,0) k).2)) &&
      decide ((lk 64 CE (0,0) k).2 = 45*b+i+1)) = true at row
  rw [lkE] at row
  simp only [Bool.and_eq_true, decide_eq_true_eq] at row
  have hval : 45*b+i+1 = v := by dsimp [b,i]; omega
  have hend := row.2.trans hval
  refine ⟨(E0 k).1, by rw [← hend]; exact row.1.2, ?_⟩
  rw [← hend]
  change E0 k ∈ extEdgesLit
  rw [E0_eq]
  rw [getD_lt _ (by rw [lengths_ok.1]; exact row.1.1)]
  exact List.getElem_mem _

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.fixed_vertex_parent
