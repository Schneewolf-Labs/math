import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c935M : Machine 4 := unpackMachine4 22153469207
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c8033233c340c0d30c37003200fc40031030c433000000003000fc00c00d
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff30f0cc0c30330ccfc30c33b03f2c3fcb00f203cc83f32c33c83cce
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 22793469207
noncomputable def c936tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114b4a04000000228100009888a04000012d2812ea403c6982fa900f1a60000000004000004531100962403c698000280f1a68
noncomputable def c936tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4b114c6494b7d00f192595f403c6496f7d00f1925c4b003c649752c00f1925c4b0000247752c000091d0174000249405d00f1925
noncomputable def c936tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31671573) c936tlll c936tllr
noncomputable def c936tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdf478d1f2405d1e347c92df478d1f2657d1e347c9bdf514c649712c1e347c9017514c6494b7d453192595f514c649752c1e347c9
noncomputable def c936tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x96240000e08b7bc52dbe995ef14b6fa6f7bc52dbe9016f14b6fa712bc52dbe92ea514b6f86fa9452dbe1000b14b6fa752bc52dbe9
noncomputable def c936tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2579468835809) c936tlrl c936tlrr
noncomputable def c936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3654015981861) c936tll c936tlr
noncomputable def c936trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdee78a74db52b9e29d362dee78a74da57b9e29d36000a78a74d805b9e29d36000a0001228002c53148a000a00274db12b9e29d36
noncomputable def c936trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x962478a711a5890007c462ea4001f11afa90007c462dee98a74da57ba629d36016e98a74db12ba629d36d4ae98a74daf7ba629d36
noncomputable def c936trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711105846) c936trll c936trlr
noncomputable def c936trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x98a5a5cba780f14d2be9e03c53480000009697bea498a711800500f14d2bea478a711a5892629c462ea498a711a58780f14d2
noncomputable def c936trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d00078cbbdf478a5aff12c00078cbd4b0001e32cb7d1e296bfc4b078a5aff52c1e296bf017478a5afe57d1e296bf
noncomputable def c936trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31627435) c936trrl c936trrr
noncomputable def c936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801311464518) c936trl c936trr
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801279837058) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x114c4078a6293c5200240038000), (unpackWindows 17 3 5 0x5efa95f45be805d6a58c4b17bde57b96f7d4af895c05bdf522ea52c480028000), c936t⟩
theorem c936tlll_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlll.values = true := by
  decide +kernel
theorem c936tllr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tllr.values = true := by
  decide +kernel
theorem c936tll_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31671573) c936tlll c936tllr (by decide +kernel) c936tlll_closed c936tllr_closed
theorem c936tlrl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlrl.values = true := by
  decide +kernel
theorem c936tlrr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlrr.values = true := by
  decide +kernel
theorem c936tlr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2579468835809) c936tlrl c936tlrr (by decide +kernel) c936tlrl_closed c936tlrr_closed
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3654015981861) c936tll c936tlr (by decide +kernel) c936tll_closed c936tlr_closed
theorem c936trll_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trll.values = true := by
  decide +kernel
theorem c936trlr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trlr.values = true := by
  decide +kernel
theorem c936trl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711105846) c936trll c936trlr (by decide +kernel) c936trll_closed c936trlr_closed
theorem c936trrl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trrl.values = true := by
  decide +kernel
theorem c936trrr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trrr.values = true := by
  decide +kernel
theorem c936trr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31627435) c936trrl c936trrr (by decide +kernel) c936trrl_closed c936trrr_closed
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801311464518) c936trl c936trr (by decide +kernel) c936trl_closed c936trr_closed
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801279837058) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 21833477207
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff338c323338003ffc73f13fc703100000310fc700d
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 22473477207
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03303fcccec034c32f33bff1cfc4ff1c0c400030000310fc400d
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 21769493207
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc034c3233383f10000c0000c400d
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 21769509207
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c8cce0fc400000c700d
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 21769533207
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fff3380ff30c803dc0f4cce3fc43f1cfc40310000c00c0c7ff1
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 21833557207
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f43fdcfc4ff1ffc4c31f0c40310003000c0c43f1
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc0303ff0fff0c8cce3ff7ffd30cbcce
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 22473557207
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70310003c0000c43f1
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ffccef0f4c323338c33
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 21769573207
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf43f1c0f433d3f0003100000c03300331
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3338fce03fccf2cff4c323cc8ff2
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 21769589207
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccce33c8ff23f3b0fdcff43f10000031c0f4c32
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 21836645227
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000000c00c43f1
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0c303ffcce30cb00e33380c3
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 21836645247
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000000c00c43f1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0c303ffcce30cb00e33380c3
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 21836645287
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cfc4ff1ffc7031000000c00c43f1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0c303fc003c038ccef3380c3
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 21836645347
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000000c00c43f1
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0c303ffcce30cb00e33380c3
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 21836645367
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c3003fc30ce0c0c8c00e3030c03f1c00c8c00c00003000c000c4c032
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 2) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 21836645387
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cfc4ff1ffc7031000000c00c43f1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff030f0c303fc003c038ccef33b003
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 21836645467
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000003c00c43f1
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0c303ffcce30cb00e33380c3
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 21836645567
noncomputable def c953tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5901ef7d452a4003df520a9000f7d4b424003df50b69000079c000000004014a9000079c82a40001e70059000f7d4
noncomputable def c953tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228182a4f7bdf52d093def7d42da4f7bdf500593def7d482a407bdf52d0901ef7d42da407bdf514a93def7d4
noncomputable def c953tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1419757156308) c953tlll c953tllr
noncomputable def c953tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14a5000053e016c00020980028009b36000af7d6cd8b6800003820000fab4a054a5000038282940000e08002800048a
noncomputable def c953tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb41407bd4f94a501ef53e829407bd4fad05000f53eb41400014f94a5000f53e8294003d4f8b68000f53e
noncomputable def c953tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243315107134) c953tlrl c953tlrr
noncomputable def c953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1233537) c953tll c953tlr
noncomputable def c953trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x281efaca8294003eb2ad05000faca016c003eb28b683def53e5294f7bd4fa0a53def53eb414f7bd4f94a5000faca
noncomputable def c953trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b3defaca8294f7beb2ad053defaca2da0f7beb28002bdefaca829407beb2ad0501efaca2da007beb294a53defaca
noncomputable def c953trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418683415242) c953trll c953trlr
noncomputable def c953trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d0501f592bb414001e4ad4a501f592b829407d64ad4a5000792b016cf7be15800000096970000f7d5a5e0a5000792b
noncomputable def c953trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf7d656c05b3df5943000a07d656cb683df592b5294f7d64ae0a53df592bb414f7d64ac05b0007943
noncomputable def c953trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783833585963) c953trrl c953trrr
noncomputable def c953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24429656150) c953trl c953trr
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783833560382) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1efabdef03de003c0048000), (unpackWindows 7 3 5 0x2d8b685a0a8294a5280028000), c953t⟩
theorem c953tlll_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlll.values = true := by
  decide +kernel
theorem c953tllr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tllr.values = true := by
  decide +kernel
theorem c953tll_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1419757156308) c953tlll c953tllr (by decide +kernel) c953tlll_closed c953tllr_closed
theorem c953tlrl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlrl.values = true := by
  decide +kernel
theorem c953tlrr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlrr.values = true := by
  decide +kernel
theorem c953tlr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243315107134) c953tlrl c953tlrr (by decide +kernel) c953tlrl_closed c953tlrr_closed
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1233537) c953tll c953tlr (by decide +kernel) c953tll_closed c953tlr_closed
theorem c953trll_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trll.values = true := by
  decide +kernel
theorem c953trlr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trlr.values = true := by
  decide +kernel
theorem c953trl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418683415242) c953trll c953trlr (by decide +kernel) c953trll_closed c953trlr_closed
theorem c953trrl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trrl.values = true := by
  decide +kernel
theorem c953trrr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trrr.values = true := by
  decide +kernel
theorem c953trr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783833585963) c953trrl c953trrr (by decide +kernel) c953trrl_closed c953trrr_closed
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24429656150) c953trl c953trr (by decide +kernel) c953trl_closed c953trr_closed
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783833560382) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 21900653207
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34ff1ffc43f10000031c0c73f1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0c303ffcce30cb00e33380c3
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 21900693207
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c8303200f3403f1c003703cd030c400310c0c40f0000000c00033c003c31
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff0f3fc00ff3030ccfc30c3fccf0e0c33b03f20fcc8ff32300383cce
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 21900733207
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dcfc4ff1ffc70310000c0000c43f1
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff030f0c303fccce00c8c32c03bcce
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 21900773207
noncomputable def c957tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24ed0238ac92eac000227405d0238ac9000114b5654000012d2810000b4b4a0752b000089d00000008a06ba90011c5801740047160ba90011c580000000040000025ab10076a400471600003562281
noncomputable def c957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5d0000926000a0001228002a5ab48ad49c0000e0ab5ac52dae9000a08e2ba4ba900003822d6b14b6ba405ac52dae993ab14b6ba4002c52dae9757408e2b26b5d0238ac9d49d14b6ba5d5ac52dae9
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780881070793) c957tll c957tlr
noncomputable def c957trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ba90000746ad6a08a74d9da900007462d6a08a74d805a8229d3693aa08a74d9d5a8229d36000ad5a74d8ba9452d72e000a00274d9d5d001192693b40046498b5d0011926ad74004649b5270229d36
noncomputable def c957trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5d02296d72d7408a5b5dd5d02296d7017408a5b5c05d0007b4b000a08a5b5e4ed02296d776a4001ecec00035696972ea4001eceebaa80114e22eaa0045389daa80114e200000025a5eba90007b3b
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293479650) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25003997478) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x46296a5ab0452d5a40048000), (unpackWindows 16 3 5 0xad74eae8b5d49da01755ad5d5a96b593aa02d6ba93b522ea5a9380028000), c957t⟩
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tll.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlr.values = true := by
  decide +kernel
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780881070793) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trl.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trr.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293479650) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25003997478) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 22156653207
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33320fccb003200fc40c0d0c0c83f00000c4330000000030003c000c31
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fcc3c30f338c0c333f0cc30e33c3b0ff2c33cb03f23003830ce
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 22156669207
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc83f3200ccb00320c0c8333200fc40031030c433000000003000fc000c0d
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff30f0cc0c30330ccfc30c338c30e33c3b0ff2c33cb03f2300383cce
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 22156677207
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f130c4031c0c7c313c00300cc00c000003000f003f00
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f3230cbfcd00cbc32cf37c0d0f3700dffc400d3034fcd
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3bfce0f38ccef33b3ce033830ecc3800e03c83f2c03b0ce
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffccff03ff0fff3ff0c30f0f303c00c303030f3c3
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 22156693207
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f32c03c83c320c0cb0c32c0cc803f1030343f00000003300000c70032
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc3003fcccc30f338c0c330f0cc30e33c38c00ec0fcb0ff23303830ce
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 22156701207
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc4f310cc7331fcc4c3100c70313c000000c03300fc03c31
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200c8c323f343cdcf37fcd3c3430dcc34c0d003700df037f0d
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c962tll c962tlr
noncomputable def c962trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33b0ce333b30ec03830e033bff20fc8ff233c8f32fcc80f2f3c800e
noncomputable def c962trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffcf0f0c30f0ffcecf38fce030c0ff
noncomputable def c962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c962trl c962trr
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962trl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962trl.values = true := by
  decide +kernel
theorem c962trr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962trr.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c962trl c962trr (by decide +kernel) c962trl_closed c962trr_closed
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 22156709207
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30340c3100fc43f000000003000cc000031
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc83332c3cc83c32c00c83032c30cb0332
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c963tll c963tlr
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccfc3003fcccc30030cc0c330f0c30ce30c38cf0e3003b0cf2c0fcb0ff2330383cce
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 22156717207
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03cb0cf2c0ccb0c320f0cb0f32c00c803f1030343f00000003300000c43032
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc3003fcccc30000cc0c330f0ccf0e0c338cc0ec3fc8c00e30c383cce
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 22156733207
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3003fc30323003830ce00fc40c3d000003300000c70032
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 22156741207
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd030f4f0fdfc3f4333100fc40031000003300fc0c7f03d
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fc33ff3030c00ff3c3fcf0f230038303203ff70032fc0c830ce
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x3f3c3300), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 22156749207
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff130c7c310fc7f0000c730000003003c03031
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8ffdfff4032f0f43fd00f703d30f73fd
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bccecc380cec33800ec0380f23ccbf320fc830e
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3c303ff0ff030f0c3cf38fceff383c3
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 22156773207
noncomputable def c968tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd41d9cda5a0baae736968d41c9cda5a35071f369682eaa7cda5a0baaa736968000b692e5a005d2d36940017564da5000002e4b1000000000040000025ab1000001692c40000280f6968
noncomputable def c968tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001228002a5ab48a000a9b4aba405d592dac101759b49754ba8000038200007b49654000592d595000125c9654000012d2810000d588a0400049622810000b4b4a04ba866d2ab9
noncomputable def c968tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c968tlll c968tllr
noncomputable def c968tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd5747cda09a0ed2736826d57564da09b55d2d3682683b564da09a0ed1f36826d57403da09805d5a4b82683b403da09805d25ab826000b692d22805d00008260174b92e09a0ed2d36826
noncomputable def c968tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x350726c9d362eaa9b274db5071ec9d36000ad5a74d8002c969d362eaa7b274d8ba81ed272e2ea19b49cb8ba8592d72e83b59cda09b55d67368262ea125c9cb80028009d36
noncomputable def c968tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3667137882150) c968tlrl c968tlrr
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719631498) c968tll c968tlr
noncomputable def c968trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x76a0001f36aba80007cdad41d9cd932b50727364cad42a9cd932b50ae7364cad41c7cd932805aad364ca016b64d932b5075a4b4ca2eab9b274db5072e4b4cad41c03d932b50a9f364ca
noncomputable def c968trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1da82d39cdaaea0b4e7369da800f9cda76a19b2736aba866c9cdaaea003e736aba81ec9cda76a09b2736aba84969cdaaea0d5a7369da84969cda76a07b2736aba826c9cda
noncomputable def c968trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2038017989850) c968trll c968trlr
noncomputable def c968trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ea19b26cec05d0007b432ea125a6cec0003569697000125a5a5cba81ec9b3baea19ce736aba82739cda76a19ce736aba81f39cdaaea164e7369da81f39cda76a09ce73680000009697
noncomputable def c968trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a6c96d72ea19b25b5e0ed6739b4383b49ce6d0f55d2739b43d5759ce6d0f55d5939b4383b47ce6d0f55d2d39b43d57403e6d0e0ed2d39b4383b564e6d0f55d1f39b43
noncomputable def c968trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2262643481411) c968trrl c968trrr
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2038055541978) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3644119096630) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 27 3 5 0x19ce539c9f39b272b4e407ce7364e6c7cdac9b2d3601ed9b48f694972b25b692d725a5abcd929b24f64c9696ad200240038000), (unpackWindows 8 3 5 0xd575076805d17552ea1a8380028000), c968t⟩
theorem c968tlll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlll.values = true := by
  decide +kernel
theorem c968tllr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tllr.values = true := by
  decide +kernel
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c968tlll c968tllr (by decide +kernel) c968tlll_closed c968tllr_closed
theorem c968tlrl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlrl.values = true := by
  decide +kernel
theorem c968tlrr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlrr.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3667137882150) c968tlrl c968tlrr (by decide +kernel) c968tlrl_closed c968tlrr_closed
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719631498) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trll.values = true := by
  decide +kernel
theorem c968trlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trlr.values = true := by
  decide +kernel
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2038017989850) c968trll c968trlr (by decide +kernel) c968trll_closed c968trlr_closed
theorem c968trrl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trrl.values = true := by
  decide +kernel
theorem c968trrr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trrr.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2262643481411) c968trrl c968trrr (by decide +kernel) c968trrl_closed c968trrr_closed
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2038055541978) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3644119096630) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 22156789207
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f40c3100fc43f0000000330003c000031
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cb0f320fccb03320c0cb0c320f0c83332
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c969tll c969tlr
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccfc3003fc03c33030cccc330f0c30ce30c38cf0e3003b0cf2c0fcb0ff2330383cce
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 22156797207
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc83332c3cc83c320c0cb0c32c0cc80c3d030c403f10fc00000000c003300000c70032
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccfc3003fcccc30030cc0c330f0c30ce30c38cf0e3003b0cf2c0fcb0ff2330383cce
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 22220693207
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f23f3c8303203f3700320fcc833310fcc40031000000f00030c403f1
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc00ff3030ccfc3033fccf0e0c338fff23cfcb0ff2300383cce
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 22220773207
noncomputable def c972tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa7bb67871071eed9e174f003d27060ec00f49c12cf003d270673c00f49c100007bb5654000012d2810000b4b4a040000002281000000004000005dab1000000d588a0405c00f49c1
noncomputable def c972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c0000826017176ae099d88000081e000a0001228002ddab48a9e20000207800280f49e1c4200000e09d399eed9e183a67bb6784b399eed9e19ce67bb6784b880000382
noncomputable def c972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24057403873) c972tll c972tlr
noncomputable def c972trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x83b0001e178b3c000785e7626001ef480598007bd22e26001ef4a7898007bd274e603df0da0e980f7c362ce603df0db10700f7c36000a00270d8002b569c36016603df0da73980f7c36
noncomputable def c972trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d3c00f76cf9cf003ddb3e0ec00f76cf000a03ddb3c05c00f76cf2cf003ddb3dd880007a439e20001e90c00035696979cf0001e17800000096972e20001e90c05c0007a43
noncomputable def c972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008970983518) c972trl c972trr
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 792453895982) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3dcf76ddab6ad200240038000), (unpackWindows 16 3 5 0x9cf0e9e0b3c41d8017139cdd39967383a602ce7883b102e2188380028000), c972t⟩
theorem c972tll_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tll.values = true := by
  decide +kernel
theorem c972tlr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tlr.values = true := by
  decide +kernel
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24057403873) c972tll c972tlr (by decide +kernel) c972tll_closed c972tlr_closed
theorem c972trl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trl.values = true := by
  decide +kernel
theorem c972trr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trr.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008970983518) c972trl c972trr (by decide +kernel) c972trl_closed c972trr_closed
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 792453895982) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 22284645207
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc83f32c03cb0cf2c00c8303200000003100fc43332
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc3c333f0c00ff0c3383cce30038c30e33c38c0c3
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 22348645207
noncomputable def c974tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc320f0c8c0320c0cb0c32033c403f1000000031003c70032
noncomputable def c974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff233fc8ccf2c0fc8c3f2c03c8c0f230ccb0f3233ccb0cf2
noncomputable def c974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c974tll c974tlr
noncomputable def c974trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c3f0e0c3383cce30c38330e0c038cc0e0f038cf0e
noncomputable def c974trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f003fc3fc3030fc033f30f0c33c30c30cccc30f30ccfc3
noncomputable def c974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c974trl c974trr
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c974t⟩
theorem c974tll_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tll.values = true := by
  decide +kernel
theorem c974tlr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tlr.values = true := by
  decide +kernel
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c974tll c974tlr (by decide +kernel) c974tll_closed c974tlr_closed
theorem c974trl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trl.values = true := by
  decide +kernel
theorem c974trr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974trr.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c974trl c974trr (by decide +kernel) c974trl_closed c974trr_closed
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 22476645247
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310000c0c00c43f1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303ffcce30cb00e33380f3
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 22476645587
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310000c3c00c43f1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303ffcce30cb00e33380f3
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 22540733207
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dcfc4ff1ffc70310003c0000c43f1
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fccce00c8c32c03bcce
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 22668693207
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd03034c0cd3333400310000033000fc0003f1
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f2c3ccb00f2c33c83c32c00c83032c30cb0332
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c978tll c978tlr
noncomputable def c978trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f30f338c0f3333cccf0e30038cc0e30c3830ce
noncomputable def c978trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fffcc3ff3cffccfff3f3fcc0ff3c3fcccfc00ff
noncomputable def c978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c978trl c978trr
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978trl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978trl.values = true := by
  decide +kernel
theorem c978trr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978trr.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c978trl c978trr (by decide +kernel) c978trl_closed c978trr_closed
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
