module
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasCoordinates
public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A common multiplier for the fixed template gradient matrices

Only the inverse planar edge matrices of the 1,797 template faces and
the two unrefined active seed faces enter this certificate. The 36,263-bit
integer is a common multiple of their nonzero integer determinants.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

def templateDetDen : Nat := 0x478e135140383573171cc89f021f2b9e9ea17300ac39988e379310c258fc2dccc7573d0813e9b42dc21db6ee8df9b5ce2575efabafee8d7e29df5a1def00856e3aad516934c15b35e9fff6a20e2ebaa5817f8d4bdb1ea236ffd12c53a55cb4323631147fd17f37459e1e57fdb0669f8bc4bd857ac4938d224bea3980646ccf2807b7dbff9b4d63fbb994c988b2812f7feea40248d8416e68d4ed21112e104e1c6d1fa4f5dbd273baec7725ee28e633265ab38659400a0caf94c098162d75c7458cf06e1659399fd3b3c9d771f07d6a85eb7ec0d4a65274463ae697f6216d93b5fe9893b23f827fa4288263c83ece501049b1cc16bbcc3777141e5e2132506fa3c187378cc39a7fe66bdacf0f0985c0812f8a3a19d57ecce3cb925ee30ae284f1a3567dc151556ae12224fe0d32a02d2458fc637cf105f0eb3313a6bcbc435e68a8993c23d6156a241d83c0a4f9245806daaa8d5003954173a59a3fe8b9b916d3a9c5c764e21b3bbb3a0a01edd4dc42bced7a154c3ae7763fba25e2e9e83fc6d677118d3e066b519d2873f8cb723757578d2e689017ed852b9f8e531fec726f7492135bfb0e865814b656ac88f631a06f4cb4ebff2e8b73e5bd97feae81554650e46dd79dac61202eabf931f16b530c51f461a5e9cbd6db70cdbf2e99f6ec72a041c582ddb8558cf6a0c2a63dab7a5b7c1c6952690c326a5f627133bd35c2acf31ee4f640120c2b5792b3b84889755cddd75eef146c17b1f78671bb933e2a54d9ff3343c329f4535a1aaca67752ce2c259871aee591ec2c9e7c75602bb6ff58f1f34d61ff282f3c299f54d5b8cf44f4795e31e5a24da3fb4607a2116f2040d3f680b49a99f7e79b4e9f1e9cdeb3bb0642c7075990389f6f7d627cfc36f7e554fff1a6f6793838889a574f709f36a9e853ce1a055db605f59141d97dd34791bab3b1a54da1f86907304a008db583c844adea561791f904a8ff41aa3756e476cb5a7db6f84fbadf7ee66a115401bdc678221381da6a356e4a31e53a110066a5cc93001a9abc135c596f1a566cba9031db90cca2fa593bc67cba97ff41cef5dce35e8a9cb6239b16b2bfcbae5468704c680cf4f4a05e23399e40b9c52af8ba09e8ad40b42771fb48f2f8ade81cb60477eff94486cde20935423c495b8be8f553ce6ea3f7baebedc5296ccd7c7edbbd8c042d5e3f0d0cd1905bfb144451f2ad23bba24f2e5df43bcba89e2a0e99eaa77a686dadb65ea995d5948e77e167b30accc83c3028546ada2a8b9a9d287a66ca41090fc65c2249d6e739d716c61fba410228c3b083850a39d7b10e289de668c3b9ff2f5ed06d0577199db3677689d5ee79c4e1720dad4dc40378bef334d89c3c0970be945ee552f4c4083d86cd28286daab3a281394fceb2ae40634204562b29c5f362894ab12a687f39f4e47016f7994986406c00a3440f969f6bd9cb8ed16add53533a60e5f2510e99bffa513c4c17f747557baf6701ad82ad6959ce1228f4bab936b84c2b28c1544fd4507e30c772f3df8c4ea07849bf1af16f60b672ebd67301d865e7fc9f0b9bccf573a4f6bb4c73a3c845b5e2937fb3108a93d23f1d0121afd3315d2eb5210c60d33009b8ef13c3f598cc98fa070b24b9aecb08cc28a806d57ab322a35f5fb4f02663c933665ac1e39c80c60b59b5a44d18b50c0dd9a8fb9828693b7c592faa773d4a66dac9c7c4d1480ca99d10a8c567308b38b4e672f301aed9b9e8dc64ec66171dadf6763b177ad453451f318d2fdc8c2bee5a44fc4fc548742708d927b5acecc605faee66b1c042906298afbb527e773dbfb64250a88759228c60061f6bfb7835e9145a7cfdab2683a7c5e64a1d5d2e06e02c777df6175c57650f3305f384d43d521f86a513eb3959dbf22c0ae0c114533e904e42300f1702bdf671b2d2b41016ef3b919995f6c10793389b3f278068b14e661614d90b35f2fc9f1ef9742badecc9a53fce22008ce491902e05ca3fb5b5d2853b50ff36ba4451673c55f4ee9cddc8054c2ccbab04ec3d2e666a14409fa677d7202c0d814ebba47defb5c45a78bed740ff243602a1cd75c01277361fb525a002807b6ccb405382412d63ce318485abfc9b0c9fc6438bede960c926c0aedc5479b2165fd1a79453641fa45e249f4cae1abae4b9e83d18e51571d77abb473ea7ce2fb240cf0ea5ac3f28cda30bcb37e3c23181477b06d2eaac3e0a55ff6acd58f79f5a301db0c8a78cfb0ab190338e6a1b56341dff426e999f08da1260331fe1976155ee0601fba2d16beb76b0889eb12f471ebe6d4d16e219d69d39aa47f6dde3085dbf76ac7afae65dfcfc730a854f29a3aa13b4dede66ae49246b7c711f59a871a4403a4669e46fffd77e2df13a652d450eeebb831806118805e4b9b5d5859cb43d7c94fcc5d551b79ae3309307023c0e98d2a53c390e5def1b712caffda8d663c505e087ee457cfe631948f4b1e2d7000377ffa1761a452b00f149fc211c909a5e4defe291040221870f769b6cc463e7f0feed2da481fce83ac43a07d486566a0024f6324a7130f89d08d1f06025a2cf88a452b73ca3e93f70fcafafb40324c45249f5df381f82f23142a49fa19ea9f030270e7af3ef6ee7a1ce012f2a59b8e7509e6a8308f930fb549acc500578570de480f3afd449e35f6031f5bf8029d758e0749b01922467eaf89a404848eaba4905b9f5e02cd7ce0efd06aa76e6bb4c20b5fe719eb1cd0bbe8e544164511eb857c28d3a8427f1904433320fb5bfda4fee9bd08b8db61265aec993acf4c28bcd33cc16c60a8243db53fe73d1b9f103161541166e31de659e100368fa51cf705cbc465456704abe7d76265a691d8f37921483844db0cd0a5c116a29ccf0cfac727f82da2d3dfbad93f646c43bf5f5c016b761d0b4c7c7f3af332f7eded1ecc85525f5e7b2f80cd60a9c3a3b55e151dc012c0ae4d173bbc3e0a2fb95e92872510dd3cbf52e690351145357ca3b9ee19d4656b163f5309003318eeca83b7270aa56db8fa899dd5694a6b516c328429dd2da6666f41b96ffc21d913f6471d6d4f3cc240bd187570cae99cd7249a40d1a927919200c05a905dbd773d42c807c26015110b1711385aa089d110d0b4e96cf04052db89ad9ee1106c990ab64542e09e3b3c64d4e4878b84e0c147a78449dbb52b93dde7acf7dbe238d9ba2b1426e6eaa2da3ebadc1177ba74e09368fefbe28ce527d8761fb4652a417284f63a6fae239616a640ca53debf5c4f43d46da81f3537b9ff20bde140878de9aed56a491f97081754531dbb56101be04f392c56c176591412b3fb15470ebb756599ec0233809576c6365413aa9054158fdb78764ed732fd1e00cf938dc2c94389f90e66ade0e712de61820146f554c6f36ea1cf7dd3a1bef14d18525b8b3f41a73f8c4e30de367df98836aa5fa3da4f0a7bff6be73efeec424692d5bf3c2400cfb8106bf8562e9bf0f4b07c8d528040aa7bd161c815ecd2f53470cb5d689f522fe499e6540cf872a8240110cded44810fa3dec0a8d65f145ac71a6f8128d46e1858d73391e5e776dc4c8ff2e637e973eea0289b88c84e188a0db9d8306e96b8884efa72eee49c8266e1bba1bdf8e963fca8ddbcc7b37228b572be09637c51706865a3fb04ecf061923cee9cdeb81984425b25e5a5c8c693fb40721a287ed9fb6f145383126277f988d0935723f4d05b04f22bb829431808d949a1c6813d4cdabec4224fbece6334e1dde359252fba1fcc1b36362610e775ce1ef62bb7e6937be1a75f85790d8aff166fef37de9b3409aa51a90b0cc07abd67953291e9f240d70e0ef4afe495623985fb7ef9869e92f6471f6245ad43ca266be2285a73de97d2237c11c8eaac6aaeba5dc1f87922b24d24b18db7d45caf275c94600ce19cd2fa722abe534f82fb3939f4cc39d92f3455ec5f0fd6e03797be6e527e7c728c518a341a8ac0cf097b9b09e7738f05cbfd9e34c73a7d5f957ae6ee720cfc51217d5aeba7cf627a3d6ed0ab76e6c3dd6570f66c4438a62ea724681162978f9b3a3ee1ebb027a54915fab92e4e0368d120fdd97e95ad3ebf8673841c9456ba0c9a767b5dcf71f0f03ae4f22470cd2cfcd6df0d5d435d480d9918ee46722db388dfdc5ca28af42817322baec4b92ef3f1165d8af62e0c2baecfe1aa025ecd413d4b7b53adc4627f83df287ee6999cea80a8c59845a1cf7abb4211c9841cd7e7ecef90962c05f3a9ea4696821159743b61c9409fd4ea1efce10776a6272fe4315436fe517f345d065563cb42825dabf92c7ae34b7fd00a1f2af59514178328840d58e1ebc97680daed679fc6b544ca03e0dd7ec2f011289981597e2e40d409c6b68315996558aa29ba96d1a3a10f7cbf009897a69402f77c3da5188ce78d369bcb517b5103939471a37769cf165a295b3043e8bf28d8c1e0fa242b86b628ff598b5fdc8a4ff25fe2654f06a38c290abf09bf423564ca6511a895e4a49f620b788ea4710ae6c836ca44eadae9b9fbcbe7066eb34e2a2a6fe4176156eb5a6b20a4a973a83af083a3a0d04b7bfc26a166e41bc0230b45141b9d40498f5e691415bfb28c4068ef3c7c04796b777080b3b8cc1117037c2588da2b6ad7e8fa652c8b46906fa2aff87ff46458dd5862a00ed8635b861c5fdbf09ed4f5c5c88113b304b688eaecec6d7d7554e7ac2a41acf13235749b5aee69083de340ac5e1e9b8fd4820de13e13e37142e981817ea167bdc893718265ad660f71ca6e2d23527caa0f4bbdcf7bea0ff4be514ffbff32af1cc88bd37613db02e05aca7cff9757528687e2f9ab1f665911e7b994dd9bfed4caab5cdb5f95a4415997607f845c0b7a6834f5d6ac16358bba5f4769dc6e13490ffd82c986417fde370c303d1aaaa63553665ef5b7bf195247c20554c066484a623c87ca34e8d683fc878057526ef91820992e2e9e8a9e9ccb5401f521094636edafda033153dc40e17625b97fe7e54362b945c283dbd1b615b49d08b659e679aa62ffc50fc0eeef707b7ef3a8edd219deeed4269d361b3bfb07cb4e84f9f06b32bd4e20b294faac98cb7817402f0baa66922378f048a4d341f137ca2c132132e30b2e3a488466df643f7aea817bedfc4ee81801485810077169b9940c6838d0c14ca3b96f7cf2d1152b17b12fc879a26a0fe0fc38a35e322bfcff859e1594cd8bdb33fdf8a208bf7fd465d3090e5f70e48f8a725f055ea8da5566b2edef8e82b315387511405d0da0f4cb277bd8a613dc1aafd8dbf499c50e9dab386bf9fb2185f0e8c0861cbb177a13e921952e9538fbf59044c24994778a8dd81a4b29034b7432090b6ac11cc299bd54e0ebca6d8dcab25dfb8c6420331f7acc5e022fb2d96ca4be28a8fecea55a9ea7d6a2d776a63dd41ecdb3a47015930f3759651600eebe2f6a38fd130096835869d84777eef0a773795aac7c04b0db0c1cd3233957ef975b514132b074d43eab142eaf8e8f2035a89ffaec81c87f80126975ab9323c3449e5e47f511e7120edec4829f3a030154b82e32176ddba1e1fb243e806f574d957685f4bb7a6b3dfc0a3ac7326f0dbafe2e351d8b4dbbac5567b39b14594db35e6e962e32ac28e9dc50c37e083658277bec14608e2e31856b3b5a6b2336e1b91b41672689e75c8a356dd1ef8874e9739c7ed4cd0b1190959ca1b061b532a90e33614130130d408371d7f14cc7e57f7e2ee53548d00c3e1f195be7a97f894ca7340086390a3a7c6fd6a0caffb4fce83dce9c21229b75be5a5c95c9eecce38f53b21a8d49eba4958217e4d4ed617ac01e5a35071b290dda9246b3f5641f51b0a2af8595eff04da43460cc7095143f995d158d575626689d2004c66135e9dd7a8f389160bbf50657961f0504713a91a7ed12f2ee7c75abca2fdb0c48a88c0666a2b0fb0993138b8661f749032599350712bf4724069ef626836a234da7b1dc46fced99ab162cef9e6d77dbc40fdb58b8446a82d280c0e4b56b94976a09116ae14c411fa8f03b03c559bf5bdb9bcfd4ccc97b1f2100f9bc8417c10843b88dc595a74703851a25056c9e808e34b6a19898c356bc02f19ed7b21f155719f273a15015f42c6b89c2cc915360cfa4d1cc035bcba66cd8520de37e67e618d141acaa1fa6f31a8cf586b802e30a5c23530ec92c6ae49c90713eb6453718a9d0b961a0c3209130fcd4e04aa24aeabffa06899a29456be77c3e8c3ea11207efee1f6ba7ce5d4a9c0b5ef64465887c572f0988f45115b6d98e02e12d1feb6e20770c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def baseMatrixFace (q : Nat) := if q=1797 then (0,3,4) else if q=1798 then (1,4,5) else F0 q

def rawPoint (v : Nat) : Rat × Rat := scaledPoint footprintDen (originalInt v)

def baseTriGrad (a b c : Rat × Rat) (x y : Rat) : Rat × Rat :=
  let u := (b.1-a.1,b.2-a.2)
  let v := (c.1-a.1,c.2-a.2)
  let d := u.1*v.2-u.2*v.1
  ((x*v.2-y*u.2)/d,(u.1*y-v.1*x)/d)

def invCols (f : Nat × Nat × Nat) : (Rat × Rat) × (Rat × Rat) :=
  let g := baseTriGrad (rawPoint f.1) (rawPoint f.2.1) (rawPoint f.2.2)
  (g 1 0,g 0 1)

def baseMatrixCheck (f : Nat × Nat × Nat) : Bool :=
  let (u,v) := invCols f
  [u.1,u.2,v.1,v.2].all (fun t => decide (t.den∣templateDetDen ∧ -(2^168:Rat)≤t ∧ t≤2^168))

private def matrixChunk (a n : Nat) : Bool :=
  (List.range' a n).all (fun q => baseMatrixCheck (baseMatrixFace q))

/-- `baseMatrixFace` with the face read from the chunked face table. -/
private def matrixFaceF (q : Nat) : Tri :=
  if q=1797 then (0,3,4) else if q=1798 then (1,4,5) else lk 64 CF (0,0,0) q

private theorem matrixFaceF_eq : matrixFaceF = baseMatrixFace := by
  funext q
  unfold matrixFaceF baseMatrixFace
  rw [lkF]

private def matrixChunkF (a n : Nat) : Bool :=
  (List.range' a n).all (fun q => baseMatrixCheck (matrixFaceF q))

private theorem matrixChunkF_eq : matrixChunkF = matrixChunk := by
  funext a n
  unfold matrixChunkF matrixChunk
  rw [matrixFaceF_eq]

private theorem matrixChunk_split (a m n : Nat) (h1 : matrixChunk a m=true)
    (h2 : matrixChunk (a+m) n=true) : matrixChunk a (m+n)=true := by
  unfold matrixChunk at *
  rw [← List.range'_append_1, List.all_append, h1, h2]; rfl

set_option maxRecDepth 10000 in
private theorem matrix_0 : matrixChunk 0 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_8 : matrixChunk 8 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_16 : matrixChunk 16 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_24 : matrixChunk 24 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_32 : matrixChunk 32 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_40 : matrixChunk 40 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_48 : matrixChunk 48 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_56 : matrixChunk 56 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_64 : matrixChunk 64 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_72 : matrixChunk 72 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_80 : matrixChunk 80 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_88 : matrixChunk 88 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_96 : matrixChunk 96 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_104 : matrixChunk 104 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_112 : matrixChunk 112 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_120 : matrixChunk 120 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_128 : matrixChunk 128 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_136 : matrixChunk 136 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_144 : matrixChunk 144 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_152 : matrixChunk 152 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_160 : matrixChunk 160 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_168 : matrixChunk 168 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_176 : matrixChunk 176 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_184 : matrixChunk 184 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_192 : matrixChunk 192 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_200 : matrixChunk 200 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_208 : matrixChunk 208 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_216 : matrixChunk 216 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_224 : matrixChunk 224 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_232 : matrixChunk 232 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_240 : matrixChunk 240 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_248 : matrixChunk 248 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_256 : matrixChunk 256 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_264 : matrixChunk 264 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_272 : matrixChunk 272 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_280 : matrixChunk 280 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_288 : matrixChunk 288 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_296 : matrixChunk 296 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_304 : matrixChunk 304 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_312 : matrixChunk 312 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_320 : matrixChunk 320 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_328 : matrixChunk 328 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_336 : matrixChunk 336 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_344 : matrixChunk 344 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_352 : matrixChunk 352 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_360 : matrixChunk 360 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_368 : matrixChunk 368 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_376 : matrixChunk 376 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_384 : matrixChunk 384 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_392 : matrixChunk 392 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_400 : matrixChunk 400 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_408 : matrixChunk 408 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_416 : matrixChunk 416 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_424 : matrixChunk 424 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_432 : matrixChunk 432 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_440 : matrixChunk 440 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_448 : matrixChunk 448 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_456 : matrixChunk 456 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_464 : matrixChunk 464 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_472 : matrixChunk 472 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_480 : matrixChunk 480 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_488 : matrixChunk 488 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_496 : matrixChunk 496 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_504 : matrixChunk 504 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_512 : matrixChunk 512 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_520 : matrixChunk 520 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_528 : matrixChunk 528 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_536 : matrixChunk 536 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_544 : matrixChunk 544 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_552 : matrixChunk 552 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_560 : matrixChunk 560 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_568 : matrixChunk 568 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_576 : matrixChunk 576 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_584 : matrixChunk 584 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_592 : matrixChunk 592 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_600 : matrixChunk 600 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_608 : matrixChunk 608 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_616 : matrixChunk 616 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_624 : matrixChunk 624 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_632 : matrixChunk 632 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_640 : matrixChunk 640 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_648 : matrixChunk 648 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_656 : matrixChunk 656 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_664 : matrixChunk 664 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_672 : matrixChunk 672 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_680 : matrixChunk 680 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_688 : matrixChunk 688 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_696 : matrixChunk 696 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_704 : matrixChunk 704 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_712 : matrixChunk 712 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_720 : matrixChunk 720 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_728 : matrixChunk 728 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_736 : matrixChunk 736 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_744 : matrixChunk 744 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_752 : matrixChunk 752 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_760 : matrixChunk 760 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_768 : matrixChunk 768 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_776 : matrixChunk 776 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_784 : matrixChunk 784 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_792 : matrixChunk 792 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_800 : matrixChunk 800 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_808 : matrixChunk 808 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_816 : matrixChunk 816 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_824 : matrixChunk 824 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_832 : matrixChunk 832 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_840 : matrixChunk 840 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_848 : matrixChunk 848 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_856 : matrixChunk 856 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_864 : matrixChunk 864 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_872 : matrixChunk 872 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_880 : matrixChunk 880 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_888 : matrixChunk 888 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_896 : matrixChunk 896 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_904 : matrixChunk 904 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_912 : matrixChunk 912 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_920 : matrixChunk 920 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_928 : matrixChunk 928 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_936 : matrixChunk 936 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_944 : matrixChunk 944 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_952 : matrixChunk 952 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_960 : matrixChunk 960 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_968 : matrixChunk 968 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_976 : matrixChunk 976 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_984 : matrixChunk 984 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_992 : matrixChunk 992 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1000 : matrixChunk 1000 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1008 : matrixChunk 1008 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1016 : matrixChunk 1016 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1024 : matrixChunk 1024 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1032 : matrixChunk 1032 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1040 : matrixChunk 1040 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1048 : matrixChunk 1048 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1056 : matrixChunk 1056 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1064 : matrixChunk 1064 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1072 : matrixChunk 1072 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1080 : matrixChunk 1080 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1088 : matrixChunk 1088 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1096 : matrixChunk 1096 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1104 : matrixChunk 1104 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1112 : matrixChunk 1112 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1120 : matrixChunk 1120 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1128 : matrixChunk 1128 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1136 : matrixChunk 1136 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1144 : matrixChunk 1144 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1152 : matrixChunk 1152 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1160 : matrixChunk 1160 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1168 : matrixChunk 1168 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1176 : matrixChunk 1176 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1184 : matrixChunk 1184 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1192 : matrixChunk 1192 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1200 : matrixChunk 1200 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1208 : matrixChunk 1208 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1216 : matrixChunk 1216 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1224 : matrixChunk 1224 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1232 : matrixChunk 1232 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1240 : matrixChunk 1240 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1248 : matrixChunk 1248 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1256 : matrixChunk 1256 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1264 : matrixChunk 1264 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1272 : matrixChunk 1272 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1280 : matrixChunk 1280 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1288 : matrixChunk 1288 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1296 : matrixChunk 1296 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1304 : matrixChunk 1304 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1312 : matrixChunk 1312 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1320 : matrixChunk 1320 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1328 : matrixChunk 1328 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1336 : matrixChunk 1336 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1344 : matrixChunk 1344 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1352 : matrixChunk 1352 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1360 : matrixChunk 1360 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1368 : matrixChunk 1368 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1376 : matrixChunk 1376 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1384 : matrixChunk 1384 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1392 : matrixChunk 1392 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1400 : matrixChunk 1400 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1408 : matrixChunk 1408 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1416 : matrixChunk 1416 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1424 : matrixChunk 1424 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1432 : matrixChunk 1432 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1440 : matrixChunk 1440 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1448 : matrixChunk 1448 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1456 : matrixChunk 1456 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1464 : matrixChunk 1464 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1472 : matrixChunk 1472 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1480 : matrixChunk 1480 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1488 : matrixChunk 1488 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1496 : matrixChunk 1496 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1504 : matrixChunk 1504 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1512 : matrixChunk 1512 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1520 : matrixChunk 1520 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1528 : matrixChunk 1528 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1536 : matrixChunk 1536 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1544 : matrixChunk 1544 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1552 : matrixChunk 1552 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1560 : matrixChunk 1560 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1568 : matrixChunk 1568 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1576 : matrixChunk 1576 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1584 : matrixChunk 1584 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1592 : matrixChunk 1592 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1600 : matrixChunk 1600 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1608 : matrixChunk 1608 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1616 : matrixChunk 1616 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1624 : matrixChunk 1624 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1632 : matrixChunk 1632 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1640 : matrixChunk 1640 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1648 : matrixChunk 1648 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1656 : matrixChunk 1656 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1664 : matrixChunk 1664 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1672 : matrixChunk 1672 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1680 : matrixChunk 1680 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1688 : matrixChunk 1688 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1696 : matrixChunk 1696 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1704 : matrixChunk 1704 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1712 : matrixChunk 1712 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1720 : matrixChunk 1720 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1728 : matrixChunk 1728 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1736 : matrixChunk 1736 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1744 : matrixChunk 1744 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1752 : matrixChunk 1752 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1760 : matrixChunk 1760 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1768 : matrixChunk 1768 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1776 : matrixChunk 1776 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1784 : matrixChunk 1784 8=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_1792 : matrixChunk 1792 7=true := by
  rw [← matrixChunkF_eq]; decide +kernel

set_option maxRecDepth 10000 in
private theorem matrix_all : matrixChunk 0 1799=true :=
  (matrixChunk_split 0 8 1791 matrix_0 (matrixChunk_split 8 8 1783 matrix_8 (matrixChunk_split 16 8 1775 matrix_16 (matrixChunk_split 24 8 1767 matrix_24 (matrixChunk_split 32 8 1759 matrix_32 (matrixChunk_split 40 8 1751 matrix_40 (matrixChunk_split 48 8 1743 matrix_48 (matrixChunk_split 56 8 1735 matrix_56 (matrixChunk_split 64 8 1727 matrix_64 (matrixChunk_split 72 8 1719 matrix_72 (matrixChunk_split 80 8 1711 matrix_80 (matrixChunk_split 88 8 1703 matrix_88 (matrixChunk_split 96 8 1695 matrix_96 (matrixChunk_split 104 8 1687 matrix_104 (matrixChunk_split 112 8 1679 matrix_112 (matrixChunk_split 120 8 1671 matrix_120 (matrixChunk_split 128 8 1663 matrix_128 (matrixChunk_split 136 8 1655 matrix_136 (matrixChunk_split 144 8 1647 matrix_144 (matrixChunk_split 152 8 1639 matrix_152 (matrixChunk_split 160 8 1631 matrix_160 (matrixChunk_split 168 8 1623 matrix_168 (matrixChunk_split 176 8 1615 matrix_176 (matrixChunk_split 184 8 1607 matrix_184 (matrixChunk_split 192 8 1599 matrix_192 (matrixChunk_split 200 8 1591 matrix_200 (matrixChunk_split 208 8 1583 matrix_208 (matrixChunk_split 216 8 1575 matrix_216 (matrixChunk_split 224 8 1567 matrix_224 (matrixChunk_split 232 8 1559 matrix_232 (matrixChunk_split 240 8 1551 matrix_240 (matrixChunk_split 248 8 1543 matrix_248 (matrixChunk_split 256 8 1535 matrix_256 (matrixChunk_split 264 8 1527 matrix_264 (matrixChunk_split 272 8 1519 matrix_272 (matrixChunk_split 280 8 1511 matrix_280 (matrixChunk_split 288 8 1503 matrix_288 (matrixChunk_split 296 8 1495 matrix_296 (matrixChunk_split 304 8 1487 matrix_304 (matrixChunk_split 312 8 1479 matrix_312 (matrixChunk_split 320 8 1471 matrix_320 (matrixChunk_split 328 8 1463 matrix_328 (matrixChunk_split 336 8 1455 matrix_336 (matrixChunk_split 344 8 1447 matrix_344 (matrixChunk_split 352 8 1439 matrix_352 (matrixChunk_split 360 8 1431 matrix_360 (matrixChunk_split 368 8 1423 matrix_368 (matrixChunk_split 376 8 1415 matrix_376 (matrixChunk_split 384 8 1407 matrix_384 (matrixChunk_split 392 8 1399 matrix_392 (matrixChunk_split 400 8 1391 matrix_400 (matrixChunk_split 408 8 1383 matrix_408 (matrixChunk_split 416 8 1375 matrix_416 (matrixChunk_split 424 8 1367 matrix_424 (matrixChunk_split 432 8 1359 matrix_432 (matrixChunk_split 440 8 1351 matrix_440 (matrixChunk_split 448 8 1343 matrix_448 (matrixChunk_split 456 8 1335 matrix_456 (matrixChunk_split 464 8 1327 matrix_464 (matrixChunk_split 472 8 1319 matrix_472 (matrixChunk_split 480 8 1311 matrix_480 (matrixChunk_split 488 8 1303 matrix_488 (matrixChunk_split 496 8 1295 matrix_496 (matrixChunk_split 504 8 1287 matrix_504 (matrixChunk_split 512 8 1279 matrix_512 (matrixChunk_split 520 8 1271 matrix_520 (matrixChunk_split 528 8 1263 matrix_528 (matrixChunk_split 536 8 1255 matrix_536 (matrixChunk_split 544 8 1247 matrix_544 (matrixChunk_split 552 8 1239 matrix_552 (matrixChunk_split 560 8 1231 matrix_560 (matrixChunk_split 568 8 1223 matrix_568 (matrixChunk_split 576 8 1215 matrix_576 (matrixChunk_split 584 8 1207 matrix_584 (matrixChunk_split 592 8 1199 matrix_592 (matrixChunk_split 600 8 1191 matrix_600 (matrixChunk_split 608 8 1183 matrix_608 (matrixChunk_split 616 8 1175 matrix_616 (matrixChunk_split 624 8 1167 matrix_624 (matrixChunk_split 632 8 1159 matrix_632 (matrixChunk_split 640 8 1151 matrix_640 (matrixChunk_split 648 8 1143 matrix_648 (matrixChunk_split 656 8 1135 matrix_656 (matrixChunk_split 664 8 1127 matrix_664 (matrixChunk_split 672 8 1119 matrix_672 (matrixChunk_split 680 8 1111 matrix_680 (matrixChunk_split 688 8 1103 matrix_688 (matrixChunk_split 696 8 1095 matrix_696 (matrixChunk_split 704 8 1087 matrix_704 (matrixChunk_split 712 8 1079 matrix_712 (matrixChunk_split 720 8 1071 matrix_720 (matrixChunk_split 728 8 1063 matrix_728 (matrixChunk_split 736 8 1055 matrix_736 (matrixChunk_split 744 8 1047 matrix_744 (matrixChunk_split 752 8 1039 matrix_752 (matrixChunk_split 760 8 1031 matrix_760 (matrixChunk_split 768 8 1023 matrix_768 (matrixChunk_split 776 8 1015 matrix_776 (matrixChunk_split 784 8 1007 matrix_784 (matrixChunk_split 792 8 999 matrix_792 (matrixChunk_split 800 8 991 matrix_800 (matrixChunk_split 808 8 983 matrix_808 (matrixChunk_split 816 8 975 matrix_816 (matrixChunk_split 824 8 967 matrix_824 (matrixChunk_split 832 8 959 matrix_832 (matrixChunk_split 840 8 951 matrix_840 (matrixChunk_split 848 8 943 matrix_848 (matrixChunk_split 856 8 935 matrix_856 (matrixChunk_split 864 8 927 matrix_864 (matrixChunk_split 872 8 919 matrix_872 (matrixChunk_split 880 8 911 matrix_880 (matrixChunk_split 888 8 903 matrix_888 (matrixChunk_split 896 8 895 matrix_896 (matrixChunk_split 904 8 887 matrix_904 (matrixChunk_split 912 8 879 matrix_912 (matrixChunk_split 920 8 871 matrix_920 (matrixChunk_split 928 8 863 matrix_928 (matrixChunk_split 936 8 855 matrix_936 (matrixChunk_split 944 8 847 matrix_944 (matrixChunk_split 952 8 839 matrix_952 (matrixChunk_split 960 8 831 matrix_960 (matrixChunk_split 968 8 823 matrix_968 (matrixChunk_split 976 8 815 matrix_976 (matrixChunk_split 984 8 807 matrix_984 (matrixChunk_split 992 8 799 matrix_992 (matrixChunk_split 1000 8 791 matrix_1000 (matrixChunk_split 1008 8 783 matrix_1008 (matrixChunk_split 1016 8 775 matrix_1016 (matrixChunk_split 1024 8 767 matrix_1024 (matrixChunk_split 1032 8 759 matrix_1032 (matrixChunk_split 1040 8 751 matrix_1040 (matrixChunk_split 1048 8 743 matrix_1048 (matrixChunk_split 1056 8 735 matrix_1056 (matrixChunk_split 1064 8 727 matrix_1064 (matrixChunk_split 1072 8 719 matrix_1072 (matrixChunk_split 1080 8 711 matrix_1080 (matrixChunk_split 1088 8 703 matrix_1088 (matrixChunk_split 1096 8 695 matrix_1096 (matrixChunk_split 1104 8 687 matrix_1104 (matrixChunk_split 1112 8 679 matrix_1112 (matrixChunk_split 1120 8 671 matrix_1120 (matrixChunk_split 1128 8 663 matrix_1128 (matrixChunk_split 1136 8 655 matrix_1136 (matrixChunk_split 1144 8 647 matrix_1144 (matrixChunk_split 1152 8 639 matrix_1152 (matrixChunk_split 1160 8 631 matrix_1160 (matrixChunk_split 1168 8 623 matrix_1168 (matrixChunk_split 1176 8 615 matrix_1176 (matrixChunk_split 1184 8 607 matrix_1184 (matrixChunk_split 1192 8 599 matrix_1192 (matrixChunk_split 1200 8 591 matrix_1200 (matrixChunk_split 1208 8 583 matrix_1208 (matrixChunk_split 1216 8 575 matrix_1216 (matrixChunk_split 1224 8 567 matrix_1224 (matrixChunk_split 1232 8 559 matrix_1232 (matrixChunk_split 1240 8 551 matrix_1240 (matrixChunk_split 1248 8 543 matrix_1248 (matrixChunk_split 1256 8 535 matrix_1256 (matrixChunk_split 1264 8 527 matrix_1264 (matrixChunk_split 1272 8 519 matrix_1272 (matrixChunk_split 1280 8 511 matrix_1280 (matrixChunk_split 1288 8 503 matrix_1288 (matrixChunk_split 1296 8 495 matrix_1296 (matrixChunk_split 1304 8 487 matrix_1304 (matrixChunk_split 1312 8 479 matrix_1312 (matrixChunk_split 1320 8 471 matrix_1320 (matrixChunk_split 1328 8 463 matrix_1328 (matrixChunk_split 1336 8 455 matrix_1336 (matrixChunk_split 1344 8 447 matrix_1344 (matrixChunk_split 1352 8 439 matrix_1352 (matrixChunk_split 1360 8 431 matrix_1360 (matrixChunk_split 1368 8 423 matrix_1368 (matrixChunk_split 1376 8 415 matrix_1376 (matrixChunk_split 1384 8 407 matrix_1384 (matrixChunk_split 1392 8 399 matrix_1392 (matrixChunk_split 1400 8 391 matrix_1400 (matrixChunk_split 1408 8 383 matrix_1408 (matrixChunk_split 1416 8 375 matrix_1416 (matrixChunk_split 1424 8 367 matrix_1424 (matrixChunk_split 1432 8 359 matrix_1432 (matrixChunk_split 1440 8 351 matrix_1440 (matrixChunk_split 1448 8 343 matrix_1448 (matrixChunk_split 1456 8 335 matrix_1456 (matrixChunk_split 1464 8 327 matrix_1464 (matrixChunk_split 1472 8 319 matrix_1472 (matrixChunk_split 1480 8 311 matrix_1480 (matrixChunk_split 1488 8 303 matrix_1488 (matrixChunk_split 1496 8 295 matrix_1496 (matrixChunk_split 1504 8 287 matrix_1504 (matrixChunk_split 1512 8 279 matrix_1512 (matrixChunk_split 1520 8 271 matrix_1520 (matrixChunk_split 1528 8 263 matrix_1528 (matrixChunk_split 1536 8 255 matrix_1536 (matrixChunk_split 1544 8 247 matrix_1544 (matrixChunk_split 1552 8 239 matrix_1552 (matrixChunk_split 1560 8 231 matrix_1560 (matrixChunk_split 1568 8 223 matrix_1568 (matrixChunk_split 1576 8 215 matrix_1576 (matrixChunk_split 1584 8 207 matrix_1584 (matrixChunk_split 1592 8 199 matrix_1592 (matrixChunk_split 1600 8 191 matrix_1600 (matrixChunk_split 1608 8 183 matrix_1608 (matrixChunk_split 1616 8 175 matrix_1616 (matrixChunk_split 1624 8 167 matrix_1624 (matrixChunk_split 1632 8 159 matrix_1632 (matrixChunk_split 1640 8 151 matrix_1640 (matrixChunk_split 1648 8 143 matrix_1648 (matrixChunk_split 1656 8 135 matrix_1656 (matrixChunk_split 1664 8 127 matrix_1664 (matrixChunk_split 1672 8 119 matrix_1672 (matrixChunk_split 1680 8 111 matrix_1680 (matrixChunk_split 1688 8 103 matrix_1688 (matrixChunk_split 1696 8 95 matrix_1696 (matrixChunk_split 1704 8 87 matrix_1704 (matrixChunk_split 1712 8 79 matrix_1712 (matrixChunk_split 1720 8 71 matrix_1720 (matrixChunk_split 1728 8 63 matrix_1728 (matrixChunk_split 1736 8 55 matrix_1736 (matrixChunk_split 1744 8 47 matrix_1744 (matrixChunk_split 1752 8 39 matrix_1752 (matrixChunk_split 1760 8 31 matrix_1760 (matrixChunk_split 1768 8 23 matrix_1768 (matrixChunk_split 1776 8 15 matrix_1776 (matrixChunk_split 1784 8 7 matrix_1784 matrix_1792))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem matrix_checked (q : Nat) (hq : q<1799) : baseMatrixCheck (baseMatrixFace q)=true :=
  List.all_eq_true.mp matrix_all q (List.mem_range'_1.mpr ⟨Nat.zero_le q,hq⟩)

theorem templateDetDen_bits : 0<templateDetDen ∧ templateDetDen<2^36263 := by decide +kernel

#print axioms matrix_checked
end ConvexUnfolding.SectionK.ReliefPackets
