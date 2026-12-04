import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1967M : Machine 4 := unpackMachine4 5826311537
noncomputable def c1967tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x700b6557500c38e8400002d94c30e38e00b65574e2140c3802d955d3840c38e00b65574e0e38e3802d955d380000006552d95470e3a14c000000b0c1d08530000002c30e38e240000003000000000000000c00740c2400000030000000054b6550c00740c3802d955d38
noncomputable def c1967tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1d03000000da2530e38e0000036894000000b6550c5010001d00002d9561000000000000c5010000002d955d5875030e38000b6558430e38e0002d9561000074c02d954b7400742100000b653000001cb6552d94c0001d354b6552dd0e38e38000b65584
noncomputable def c1967tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1024824276802525516) c1967tlll c1967tllr
noncomputable def c1967tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1d00000da84c8000741955d7e1320000006550c51c08e38e38b65575f390000000000c51c08000001955d5870240c38e2d955d7ce4740c38b65575f3985030e2d955d7ce4e85030b65575f3900740c2d955d7ce4c85030b65575f3942140c2d955d7ce4c38e38b65575f39
noncomputable def c1967tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x740c39955d7e13a85030e65575f84e8e85031955d7e13a00740c65575f84e8c85031955d7e13a42140c65575f84e9030e3800036a13a30e38e0000da84e8742141955d7e13230e85065575f84c8e3a141955d7e13285085065575f84c8e38e3800036a13a
noncomputable def c1967tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1167017352489328946) c1967tlrl c1967tlrr
noncomputable def c1967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1024819054122162725) c1967tll c1967tlr
noncomputable def c1967trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x40c38e00b65538bce38e3802d954e2f40c38e00000038bc00001c00000d0170000072d9543405ce38e38000000e2f0001d000b655303ce38e380000009030001d0000000303c01d03000000090330e38e65575f84e8e38e39955d7e13a30e38e000000240c00074152d954c0f
noncomputable def c1967trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xc38e39954b64e5738e38e6552d9395ce85031954b64e5700740c6552d9395cc85031954b64e5742140c6552d9395d085030000b64e5730e38e0002d9395cc85030000b64e5738e38e54b65538bc01d030000b64e573a140c0002d9395ce38e38000b64e57
noncomputable def c1967trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1166682533343350319) c1967trll c1967trlr
noncomputable def c1967trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1d085000b65531de14214002d954c7730e85000b65531dc01d08400000d36b40c85000b65531dce3a14002d954c7730e3a10000034dae140c38b6552ce6738e38e2d954b399ce38e3800002ce671d030e00000b399e140c3800002ce671d030e2d954b399ce38e8400000d36b
noncomputable def c1967trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xe85084b6557507f4214212d955d41fc01d084b6557507f30e3a12d955d41fce38e84b6557507f3214212d955d41fc740c84b6557507f8503212d955d41fc74214152d954c7730e85054b65531dce3a14152d954c7785085054b65531dd030e84b6557507f
noncomputable def c1967trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1167017334634007671) c1967trrl c1967trrr
noncomputable def c1967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1973090210651) c1967trl c1967trr
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1166682551198671162) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 6 0x2d955d6552d90002d954b65500b6552d954b00000b2d9543000003000000), (unpackWindows 26 4 6 0x4214213a142132142100742138e3a130e3a140c3a18503211d03218508501d085038e85030e85040c8500001d038e38e30e38e40c38e85030e1d030e42140c3a140c32140c00740c000007000000), c1967t⟩
theorem c1967tlll_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tlll.values = true := by
  decide +kernel
theorem c1967tllr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tllr.values = true := by
  decide +kernel
theorem c1967tll_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1024824276802525516) c1967tlll c1967tllr (by decide +kernel) c1967tlll_closed c1967tllr_closed
theorem c1967tlrl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tlrl.values = true := by
  decide +kernel
theorem c1967tlrr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tlrr.values = true := by
  decide +kernel
theorem c1967tlr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1167017352489328946) c1967tlrl c1967tlrr (by decide +kernel) c1967tlrl_closed c1967tlrr_closed
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1024819054122162725) c1967tll c1967tlr (by decide +kernel) c1967tll_closed c1967tlr_closed
theorem c1967trll_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trll.values = true := by
  decide +kernel
theorem c1967trlr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trlr.values = true := by
  decide +kernel
theorem c1967trl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1166682533343350319) c1967trll c1967trlr (by decide +kernel) c1967trll_closed c1967trlr_closed
theorem c1967trrl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trrl.values = true := by
  decide +kernel
theorem c1967trrr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trrr.values = true := by
  decide +kernel
theorem c1967trr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1167017334634007671) c1967trrl c1967trrr (by decide +kernel) c1967trrl_closed c1967trrr_closed
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1973090210651) c1967trl c1967trr (by decide +kernel) c1967trl_closed c1967trr_closed
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1166682551198671162) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 5826311597
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0cd0ccb33203c70f100c0c30f0f00cd
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3c03cccfffc80330fcb3f23fc8cf3
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 5826319237
noncomputable def c1969tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc333f03cfc3f3f00c3c330f0000c300300c0c033f0
noncomputable def c1969tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccc0f30c0cc0c33330cc3003000ccfffc0000cc003300cc
noncomputable def c1969tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1969tlll c1969tllr
noncomputable def c1969tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1f03c73fcc003c700f1c3f30cfcc0cf3333cc03f303fcc
noncomputable def c1969tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff370fcd33f37cfcd30f37c3cdc033403cdc0f340fcd
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1969tlrl c1969tlrr
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1969tll c1969tlr
noncomputable def c1969trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f2c00cc33f2ccfc8f3f2c0fc8c3f23ff37ffcd00fcbc3f2
noncomputable def c1969trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccfcf330fccf3f3303ccf0f33c0cccc333f0ccccf33
noncomputable def c1969trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c1969trll c1969trlr
noncomputable def c1969trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00f03c3ccff3f3fccc00ff0fcc0ff300fcf03f330fcf0ff3
noncomputable def c1969trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c30cfcc33cf0cfcfc3cff0f33c3fcf0f0fc3fff0f
noncomputable def c1969trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200463) c1969trrl c1969trrr
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1969t⟩
theorem c1969tlll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlll.values = true := by
  decide +kernel
theorem c1969tllr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tllr.values = true := by
  decide +kernel
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1969tlll c1969tllr (by decide +kernel) c1969tlll_closed c1969tllr_closed
theorem c1969tlrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrl.values = true := by
  decide +kernel
theorem c1969tlrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrr.values = true := by
  decide +kernel
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1969tlrl c1969tlrr (by decide +kernel) c1969tlrl_closed c1969tlrr_closed
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trll.values = true := by
  decide +kernel
theorem c1969trlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trlr.values = true := by
  decide +kernel
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c1969trll c1969trlr (by decide +kernel) c1969trll_closed c1969trlr_closed
theorem c1969trrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrl.values = true := by
  decide +kernel
theorem c1969trrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrr.values = true := by
  decide +kernel
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200463) c1969trrl c1969trrr (by decide +kernel) c1969trrl_closed c1969trrr_closed
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 5826319337
noncomputable def c1970tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x54a69f600185d53d5295000180d529a5c00060f54a6971231154f54f280000000000c0123090000030048c4400d53ca0061700354a54
noncomputable def c1970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x748c3d53dc4500000a69f1404748c0000dc251d230354f711401e154f555701d284354f55c074a13d53d5700078400d555c000000000c501
noncomputable def c1970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128234838611312) c1970tll c1970tlr
noncomputable def c1970trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x729a7d2171d2300000240c01d200000c0f0001c0003485c0000003147020074953d5721400070d555c850001cf5557214000069f14702
noncomputable def c1970trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d254a68c7f1d230f54a45ac00180d55577300060f5555dcc00073d57214b0074800dc84cc01d254f721330001c355c852c748c0d52916b
noncomputable def c1970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1431771167) c1970trl c1970trr
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2001458257029) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x29a7d529a3d554355554f5400d53d53c354f3d528354a0000c0000), (unpackWindows 5 3 6 0x1800748748c0001c0000), c1970t⟩
theorem c1970tll_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tll.values = true := by
  decide +kernel
theorem c1970tlr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tlr.values = true := by
  decide +kernel
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128234838611312) c1970tll c1970tlr (by decide +kernel) c1970tll_closed c1970tlr_closed
theorem c1970trl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970trl.values = true := by
  decide +kernel
theorem c1970trr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970trr.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1431771167) c1970trl c1970trr (by decide +kernel) c1970trl_closed c1970trr_closed
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2001458257029) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 5826319537
noncomputable def c1971tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf0f80039e801fe01ce7a18cf80039e8002d39af3500004d79ed8733e000e7a016a8e735cc05ab39cd7320c48000180000000006018c4800018005aa01cd73000b0e6bcd4
noncomputable def c1971tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x633f39ce7a1ccfce739e873be39ce7a0f0f8e739e801ff39ce7a1ccf8e739e8833e39ce7a007f8e739e8733e01ce7a1cef80739e8633e39ce7a18ef8e739e8
noncomputable def c1971tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1704968272360) c1971tlll c1971tllr
noncomputable def c1971tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x739801cf5f40780073d7d3c18000f4958c60073d7d731801cf5f40002f3d2816318000f494f0fce739e863bf39ce7a1cefce739e80000000ca05cc60003d25
noncomputable def c1971tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x639d39cf5f40784e73d7d739939cf5f4f064e73d7d831d39cf5f4003ce73d7d631939cf5f5ce60e73d7d631839cf5f5cc60e73d7d639c39cf5f5cc64e73d7d
noncomputable def c1971tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954678653) c1971tlrl c1971tlrr
noncomputable def c1971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2254805875176) c1971tll c1971tlr
noncomputable def c1971trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20c7007372f831c39cdcbc003af3d81701e0000183c0038003817000139eac7d8c6000060f7318000183dcc6000048300019e94e098c600004833c18000120dce6000060f
noncomputable def c1971trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x739939ebecd8e74e7afb3639c39ebecd8c64e7afb3731939ebecd8c60e7afb3731839ebecdce6007afb3631801ebecdcc6007afb301e001ebecdce60e7afb3
noncomputable def c1971trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252524173103) c1971trll c1971trlr
noncomputable def c1971trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x739801cd93d8e7007364f639c000d93d8c6007364f731801cd93d8c6000364f7318000d93c0038e7afc33c1939ebeee0c74e7afbb000f39ebf0dce6000364f
noncomputable def c1971trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d39cebac0784d796773c1839add9cf064e6b767002c39cebadcc64e7364f739939cd93d8e70e7364f731839cd93dce60e7364f631939cd93d8e74e7364f
noncomputable def c1971trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702432814671) c1971trrl c1971trrr
noncomputable def c1971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32294547379) c1971trl c1971trr
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2f3d9af339cc73980739cd639ac0018000), (unpackWindows 10 3 5 0xb00f0639d0638f0639cc7318c6300038000), c1971t⟩
theorem c1971tlll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlll.values = true := by
  decide +kernel
theorem c1971tllr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tllr.values = true := by
  decide +kernel
theorem c1971tll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1704968272360) c1971tlll c1971tllr (by decide +kernel) c1971tlll_closed c1971tllr_closed
theorem c1971tlrl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlrl.values = true := by
  decide +kernel
theorem c1971tlrr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlrr.values = true := by
  decide +kernel
theorem c1971tlr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954678653) c1971tlrl c1971tlrr (by decide +kernel) c1971tlrl_closed c1971tlrr_closed
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2254805875176) c1971tll c1971tlr (by decide +kernel) c1971tll_closed c1971tlr_closed
theorem c1971trll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trll.values = true := by
  decide +kernel
theorem c1971trlr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trlr.values = true := by
  decide +kernel
theorem c1971trl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252524173103) c1971trll c1971trlr (by decide +kernel) c1971trll_closed c1971trlr_closed
theorem c1971trrl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trrl.values = true := by
  decide +kernel
theorem c1971trrr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trrr.values = true := by
  decide +kernel
theorem c1971trr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702432814671) c1971trrl c1971trrr (by decide +kernel) c1971trrl_closed c1971trrr_closed
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32294547379) c1971trl c1971trr (by decide +kernel) c1971trl_closed c1971trr_closed
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 5826335277
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3033c0c00c0c30f0c00f1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf3fcbff2c0c83f2cfc8033
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 5826335477
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd30f3c3c00c0c30f0c00f1
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf3fcbff2f0c83f2cfc8033
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 5832743217
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f403dc0f4c3df0c40f100c0c3030c70f1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcce00cf00f033b0cecfc8ff2ffc8cce
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 5835943217
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33c03f00e3338ff20fcb3f2ffcbcce
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 5839143217
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230f40fdc3f40f100c0c30f0c70f1
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fcce3fcbff23338033
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 5851943217
noncomputable def c1977tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f7294af2007d9652bc83ff6594af2007d80b2bc8000000006020c4800018087f60016f20ffd80b2bc8
noncomputable def c1977tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ff79ccaf20ffdcb32bc801f79ccaf20ffd9732bc801f7994af20ffde652bc801f65ccaf2007dcb32bc8
noncomputable def c1977tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1098918472648) c1977tllll c1977tlllr
noncomputable def c1977tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xff57294b327fd59652cc93f57294b327fd580b2cc9ff560017324fd580b2cc93f56594b324f060003ea5833a0001637fd58000795eade0000a0407dca52bd001f7994af419d580002810000000ca04fd58005cc9
noncomputable def c1977tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33712057296) c1977tlll c1977tllr
noncomputable def c1977tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3f565ce7324fd5e659cc9ff579967324fd5ca59cc93f565967327fd59659cc9ff572967324fd580b9cc93f579ccb327fd5e732cc93f572ccb327fd5e652cc93f565ccb327fd59732cc9ff572ccb327fd580b9cc9
noncomputable def c1977tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1fb2cc977407e97325dd3ffa5cc977407ee6525dd01fb2949774ffeca525dd3ffb994977407e96525dd01fa02c9774ffe80b25ddff579ce7324fd5cb39cc9ff572ce7324fd5e739cc987fa0015774ffe96525dd
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4386662358217) c1977tlrl c1977tlrr
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088210414793) c1977tll c1977tlr
noncomputable def c1977trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf995fbb4003ca57eed01ff295fbb40039657eed01fb9cc9774ffee7325dd3c3e02dfbb407f9657eed
noncomputable def c1977trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x87fa02ca4ba0ce800592e3ffa02ca4b80006652a1e00000194e080004a5438200012a50e080004a54a1e
noncomputable def c1977trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34332835565) c1977trlll c1977trllr
noncomputable def c1977trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3ffb2ce64ba1fe973992e01fb2ce64b807e973992e3ffb99664ba1fee65992e3ffa5ce64ba1feca5992e01fb29664b8ffeca5992e3ffa59664b8ffe80b992e87fa02e64b807e965992e87fa59664b807ee65992e
noncomputable def c1977trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33957845294) c1977trll c1977trlr
noncomputable def c1977trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf9cca5d807fcb329763c3f2cca5d8f0f9732976000e5cca5d807f9732976000f2cca5d807f9652976000f2953f08f0600b297601e0594bec807ee73992e3ffb9ce64ba1fee73992eff5600164f8f0f9652976
noncomputable def c1977trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf295374c003e652dd301ff994b74c003ca52dd3000e594b74c07f9652dd301ff294b74c00380038173c18000120c078000060f000f994a9f8f0fe732976000f294a9f80784a52a7e01e1994a9f8f0f80b2dcb
noncomputable def c1977trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34333731190) c1977trrl c1977trrr
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2336138434862) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1099187824093) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x339ccb392e73996652c9659017329533994b322e65994a5291652016400140018000), (unpackWindows 11 3 5 0x787c07fc3fd3ffb067407e80f03c19feac0038000), c1977t⟩
theorem c1977tllll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tllll.values = true := by
  decide +kernel
theorem c1977tlllr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlllr.values = true := by
  decide +kernel
theorem c1977tlll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1098918472648) c1977tllll c1977tlllr (by decide +kernel) c1977tllll_closed c1977tlllr_closed
theorem c1977tllr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tllr.values = true := by
  decide +kernel
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33712057296) c1977tlll c1977tllr (by decide +kernel) c1977tlll_closed c1977tllr_closed
theorem c1977tlrl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrl.values = true := by
  decide +kernel
theorem c1977tlrr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrr.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4386662358217) c1977tlrl c1977tlrr (by decide +kernel) c1977tlrl_closed c1977tlrr_closed
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088210414793) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trlll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trlll.values = true := by
  decide +kernel
theorem c1977trllr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trllr.values = true := by
  decide +kernel
theorem c1977trll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34332835565) c1977trlll c1977trllr (by decide +kernel) c1977trlll_closed c1977trllr_closed
theorem c1977trlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trlr.values = true := by
  decide +kernel
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33957845294) c1977trll c1977trlr (by decide +kernel) c1977trll_closed c1977trlr_closed
theorem c1977trrl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trrl.values = true := by
  decide +kernel
theorem c1977trrr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trrr.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34333731190) c1977trrl c1977trrr (by decide +kernel) c1977trrl_closed c1977trrr_closed
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2336138434862) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1099187824093) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 5864743217
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f7c3d03f40f100c0c30f0c70f1
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333ccfecfc8ff2ffcbcfe
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 5867943217
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03fc3e33f8ff20fcb3f2ffcbcfe
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 5871143217
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f203c70f100c0c30f0c4c3d
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03fc0f333c033ffc8cfef3fb033
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 5880743217
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f70f130f7c3100c0c3003c7c3d
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3f8033c03cff2ffc83f23ff7ffdcfc8cfe
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 5883943217
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfe3fc83f2cfcbff203f70f130f7c3100c0c3003c70fd
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03fffecff8ffe00cf0cf
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 5887143217
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2c3f43f2cfcb0f130f7c3100c0c3003c40fd
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00ff3f8033c03cccf
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 5832751217
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0fd33cbcf203c70f100c0c30c0c40fd
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03fc0f333c0333fcbff2303b033
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 5835951217
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf303bc0ecfc8ff2ffc8033
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 5839151217
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033ffc8c0ec0cf3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 5848751217
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd30f7c3dc3f70f100f7c3000c0c3003c703d
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03fff2303b3f2f0c83f23fcbc0e
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 5851951217
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c803233f7cfdc0cb0f103f7c3000c0c3003c70fd
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3300ccc33c03f00e303bff2cfc8ff2003bc0e
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 5855151217
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033ffc8c0e003f3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 5861551217
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0c30f0c30f1
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333cc3ecfc8ff2ffcbc3e
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 5864751217
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c3203f70fd33f40f1c3c7c3000c0c30f0c7c3d
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03fc3e33fbff2cfc8ff230fbcfe
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 5867951217
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf30fbc3ecfc8ff2ffc8033
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 5871151217
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fc3e3fcbff230f8033
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 5880751217
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf30f8ff2ffc80330fc80fdc3f40f100c0c30c3c73f2
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 5883951217
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333f0feffc8c3e03f8033
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 5887151217
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3f43f2cfcb0f100c0c3003c40fd
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00f30f8033003c0cf
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 5826359217
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f033ffc8033c03f3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
