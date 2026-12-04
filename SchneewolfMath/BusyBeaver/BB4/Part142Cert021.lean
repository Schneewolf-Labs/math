import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1264M : Machine 4 := unpackMachine4 780675217
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cc033230038c033cc034330d000c33001003070032
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 783875217
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xe30ccbc33200cc8f30dfcc3703320cc3700c1cc0373001000c0300100307330d
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03ccc033303cc00333003bc00ec00cc0cf3
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 2070275217
noncomputable def c1266tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48064b1d7a9e000080400000032014d9e0001436da60004cf000000000601367809c8a8ad9e02722a1ea48000201
noncomputable def c1266tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad9e001159535a933eb4dad6a4cfad36b5b1391d3dadb40267cc409b1391d3d4d6c4e474f409a933eb4d
noncomputable def c1266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1334930153265) c1266tll c1266tlr
noncomputable def c1266trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3d40001e4ecf500004830000321d20d35b133e9eab3d4001389acf50004e3e026c4cfa7aab5b133e9ea
noncomputable def c1266trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6c0265feeb5ae7d3adb4d6c0265fec09ae7d3adb4db4027191eb6d009c64700139f4eb6d35ae7d3adb
noncomputable def c1266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41607509907) c1266trl c1266trr
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4cf804e009900c800100018000), (unpackWindows 13 3 5 0x56da4db55ad935b0136ad6a9ad409ad6cf4d9f67a80048000), c1266t⟩
theorem c1266tll_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tll.values = true := by
  decide +kernel
theorem c1266tlr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlr.values = true := by
  decide +kernel
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1334930153265) c1266tll c1266tlr (by decide +kernel) c1266tll_closed c1266tlr_closed
theorem c1266trl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trl.values = true := by
  decide +kernel
theorem c1266trr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trr.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41607509907) c1266trl c1266trr (by decide +kernel) c1266trl_closed c1266trr_closed
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 3350275217
noncomputable def c1267tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c037f00d0c03400c1c0307300dc0007f030000073030000c030303c0c33001
noncomputable def c1267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c8c032fc33730cd3c3340032f033700cd30337f30dccc34f30d0033430cd
noncomputable def c1267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1267tll c1267tlr
noncomputable def c1267trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cf30f3303cc00f3c03cfc0f3300ccc00ef0038c33200ccb0332f0ccbc033
noncomputable def c1267trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c000f3f3cffcf3c003fccf30f3cf0cf3fc3cc0cf3333cf3cf3
noncomputable def c1267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1267trl c1267trr
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1267t⟩
theorem c1267tll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tll.values = true := by
  decide +kernel
theorem c1267tlr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlr.values = true := by
  decide +kernel
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1267tll c1267tlr (by decide +kernel) c1267tll_closed c1267tlr_closed
theorem c1267trl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trl.values = true := by
  decide +kernel
theorem c1267trr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trr.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1267trl c1267trr (by decide +kernel) c1267trl_closed c1267trr_closed
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 4630275217
noncomputable def c1268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d0cc3400c1c0304300d3c0c3f030000c03030cc0c33001
noncomputable def c1268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cd000c830cdcc334f0cdc0334c0cd3cc37f30d00337c0cd
noncomputable def c1268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1268tll c1268tlr
noncomputable def c1268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3f03ccc033003cf00f3f0cc8c00e00ccb033230ccbc00e
noncomputable def c1268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003ffcf30003f000f0f3cf3cf3c33ccccf3f33ccfcf3
noncomputable def c1268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1268trl c1268trr
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1268t⟩
theorem c1268tll_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tll.values = true := by
  decide +kernel
theorem c1268tlr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tlr.values = true := by
  decide +kernel
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1268tll c1268tlr (by decide +kernel) c1268tll_closed c1268tlr_closed
theorem c1268trl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268trl.values = true := by
  decide +kernel
theorem c1268trr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268trr.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1268trl c1268trr (by decide +kernel) c1268trl_closed c1268trr_closed
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 5910275217
noncomputable def c1269tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x90031181d2584400002835e31d00000e1144a2400001006961e00e8253089a7803a094c000000000c40189a4403a04ca0961100e81328a584403a04ca29611004813280000000000c0096110048132889a4401204ca0961e00e82530
noncomputable def c1269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0xa609546274000000310702a584403a02a540a583a09547902268e82551e6269100e80a9502268e813791402583a04de4502960e81379140a581204de4578c74000038e402581204de45022684813791402583a095479
noncomputable def c1269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301940495879737) c1269tll c1269tlr
noncomputable def c1269trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x258780120313e961e00480c4f009600003444d844a00000903000003107240c00009545e22761e30000e81d9844a0003a07669128000e81d800298255176269128000480980009825517620008a09549da9a78c0003a076
noncomputable def c1269trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x25527a62c00009545e2a761e30000e760d844a00039d8369128000e760da78c00039d8361e300004760c089a3a0951530008a0954697e269e00e80c4f2587803a0313e961e00e80c4f02960e825454da78c00011d83
noncomputable def c1269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 605410004831311) c1269trl c1269trr
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426928339230758) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0xe82500e80012082550000e0031000040000c0000), (unpackWindows 17 3 6 0x290008a269ea5878961e022680a58009622691a5844961169e31878c69129844a000240000), c1269t⟩
theorem c1269tll_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tll.values = true := by
  decide +kernel
theorem c1269tlr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tlr.values = true := by
  decide +kernel
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301940495879737) c1269tll c1269tlr (by decide +kernel) c1269tll_closed c1269tlr_closed
theorem c1269trl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269trl.values = true := by
  decide +kernel
theorem c1269trr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269trr.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 605410004831311) c1269trl c1269trr (by decide +kernel) c1269trl_closed c1269trr_closed
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426928339230758) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 8470275217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc37300dcf03430c1ccc0400c1cc30730010f0c33c30cc0c00030300c03030030c33c01
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c0fc003c0c0f033ccc333303cc000f300cc030e30c38c00e30334033233038cc33
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 9750275217
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc04c001cc0073c010f0c33c30000c03030cc0c00001
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303373c0d0cc3400cd0c037300dccc0400c1cc3043c0d
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330cccc0e30c38c03300cc8c00e0c0cb3032030c80c0e
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0303f0c0f0033c000f003ccc0f3033cf000f
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 11030275217
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x954470c593495a111c3164d00024c4de5874958f00000a0d0002400c45874025611c45a3d3ca240000100402556187115825685861c45600255118711580000000000c00958f0047112825684461c456000000000c401
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x31070200000c4de1c0a15a16186187185684461861c555a1618618710095987116a1555a10046187185684011861c555a10001187125685870c5934000961c45a5585684000461c555a111861871
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2565735650893) c1272tll c1272tlr
noncomputable def c1272trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4de1c9030095800033c4d63ca000009032555986187219685661861c86000003107240d685600461c862555846187218025661c3136a00958470c4da8000961c3136a2555801187219685611861c86
noncomputable def c1272trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x970c4d55b00959c31385ec025a61870c4700968461c311c959a11870c4725669861c311c9556618721335a159861c84cc95561187213325558011c84cd6856004721335a158461c84cc959a00470c47
noncomputable def c1272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1891950119) c1272trl c1272trr
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 391194211327014) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x31379861c11870011c61860461800461c31361c30470c0031000040000c0000), (unpackWindows 9 3 6 0x95a15a15895560095802552563d63ca000240000), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2565735650893) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272trl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trl.values = true := by
  decide +kernel
theorem c1272trr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trr.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1891950119) c1272trl c1272trr (by decide +kernel) c1272trl_closed c1272trr_closed
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 391194211327014) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 12310275217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd00307300d0cc343001000c03030cc0c33001
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f303cc0cf30003c003300cc8000e30038c033
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 14870275217
noncomputable def c1274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3400c1c0307300d3c0c3f030000c03030cc0c33001
noncomputable def c1274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33430cdcc334f0cdc0334c0cd3cc37f30d00337c0cd
noncomputable def c1274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1274tll c1274tlr
noncomputable def c1274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33ccc0f3f03cc0cf33003bc00ec0cc8c332f0cc8c033
noncomputable def c1274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f000ff003f300fcfcf3f33cc3cf3cf3cffcf3
noncomputable def c1274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1274trl c1274trr
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1274t⟩
theorem c1274tll_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tll.values = true := by
  decide +kernel
theorem c1274tlr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tlr.values = true := by
  decide +kernel
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1274tll c1274tlr (by decide +kernel) c1274tll_closed c1274tlr_closed
theorem c1274trl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trl.values = true := by
  decide +kernel
theorem c1274trr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trr.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1274trl c1274trr (by decide +kernel) c1274trl_closed c1274trr_closed
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 16150275217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x44a6d88133944025611e4dc4500958e793711400090031161d256440000283495914d478a0d00025e0c4587400000000c40100958e6204dc112890000040125645339e4ca000000000030000001351e0c009591004793280095846204dc0000051e0c401
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x5912a04d46dec959c00478d4f25671339e353c02560000d113591280000240c00000c41c903009594783444c959c4ce620360000204d47898959c0046203600001e0c41c09670d0001187959c3604ce61e40000003107025912800047899644a81339e6e
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40299189337) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x3988046204d479339e0047933980046204d46204e04ce7831000c40001147830000c0000), (unpackWindows 6 3 6 0x25670025625645644a000240000), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40299189337) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 21270275217
noncomputable def c1276tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0cf0c000f0303c00c30000c03030cc0c03c30
noncomputable def c1276tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc0cff00ffc333f000fc0c3f00cfc00ff0
noncomputable def c1276tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c1276tlll c1276tllr
noncomputable def c1276tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0403c10cf0400c1cf0073301cfc0730c1
noncomputable def c1276tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303343f0d003373c0d0ff073fc1cc034330d
noncomputable def c1276tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1276tlrl c1276tlrr
noncomputable def c1276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1276tll c1276tlr
noncomputable def c1276trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00ecff34033203cc80fcd00f34c3cdccf34cfcd
noncomputable def c1276trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303ccc33333cccc03330c380f0e33c38cc33
noncomputable def c1276trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1276trll c1276trlr
noncomputable def c1276trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fc0c3fc30ff003f30fcccff3000fcc03f
noncomputable def c1276trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1276trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1276trrl c1276trrr
noncomputable def c1276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1276trl c1276trr
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1276t⟩
theorem c1276tlll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlll.values = true := by
  decide +kernel
theorem c1276tllr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tllr.values = true := by
  decide +kernel
theorem c1276tll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c1276tlll c1276tllr (by decide +kernel) c1276tlll_closed c1276tllr_closed
theorem c1276tlrl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlrl.values = true := by
  decide +kernel
theorem c1276tlrr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlrr.values = true := by
  decide +kernel
theorem c1276tlr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1276tlrl c1276tlrr (by decide +kernel) c1276tlrl_closed c1276tlrr_closed
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1276tll c1276tlr (by decide +kernel) c1276tll_closed c1276tlr_closed
theorem c1276trll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trll.values = true := by
  decide +kernel
theorem c1276trlr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trlr.values = true := by
  decide +kernel
theorem c1276trl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1276trll c1276trlr (by decide +kernel) c1276trll_closed c1276trlr_closed
theorem c1276trrl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trrl.values = true := by
  decide +kernel
theorem c1276trrr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trrr.values = true := by
  decide +kernel
theorem c1276trr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1276trrl c1276trrr (by decide +kernel) c1276trrl_closed c1276trrr_closed
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1276trl c1276trr (by decide +kernel) c1276trl_closed c1276trr_closed
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 22550275217
noncomputable def c1277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30730c1003073301cfc04c0c1cc0043c30cf0c33030000c03030030c33c01
noncomputable def c1277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cdcc3373f0dccc343f0d00337300dcf03433c1cf30403c1ccf04330d
noncomputable def c1277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1277tll c1277tlr
noncomputable def c1277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300cc0f0e33c38cc3300c38c00e3303b333200cc8333203cc8c30e
noncomputable def c1277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff333fcc33fc30fccc3f33cff003f300fcc3f3033ccccf3000fc0c3f
noncomputable def c1277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1277trl c1277trr
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1277t⟩
theorem c1277tll_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tll.values = true := by
  decide +kernel
theorem c1277tlr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tlr.values = true := by
  decide +kernel
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1277tll c1277tlr (by decide +kernel) c1277tll_closed c1277tlr_closed
theorem c1277trl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277trl.values = true := by
  decide +kernel
theorem c1277trr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277trr.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1277trl c1277trr (by decide +kernel) c1277trl_closed c1277trr_closed
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 23830275217
noncomputable def c1278tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc1cfcc33001003040f30000c03030cc0c03f30
noncomputable def c1278tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3033430cdcc3373f0d0cc37330d0fc3400cd
noncomputable def c1278tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1278tlll c1278tllr
noncomputable def c1278tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332ccf343fcdcff34fccd333343ccdcf33433cd
noncomputable def c1278tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c8ccf20f3c8f0f2303c830f2cc3c80cf2
noncomputable def c1278tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1278tlrl c1278tlrr
noncomputable def c1278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1278tll c1278tlr
noncomputable def c1278trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033300380fce33f383ff20cfcb33f203fcb3ff2
noncomputable def c1278trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccfcc0ff333fccc3f3033ccccf300fcc33f3
noncomputable def c1278trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1278trll c1278trlr
noncomputable def c1278trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3ff0cfc0f3fc3cff033f300ffc03f00cfcc33f
noncomputable def c1278trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fff33ff03ffcc3ff303fcccff00ffc33ff
noncomputable def c1278trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249663) c1278trrl c1278trrr
noncomputable def c1278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c1278trl c1278trr
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xfcc3300), c1278t⟩
theorem c1278tlll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlll.values = true := by
  decide +kernel
theorem c1278tllr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tllr.values = true := by
  decide +kernel
theorem c1278tll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1278tlll c1278tllr (by decide +kernel) c1278tlll_closed c1278tllr_closed
theorem c1278tlrl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlrl.values = true := by
  decide +kernel
theorem c1278tlrr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlrr.values = true := by
  decide +kernel
theorem c1278tlr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1278tlrl c1278tlrr (by decide +kernel) c1278tlrl_closed c1278tlrr_closed
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1278tll c1278tlr (by decide +kernel) c1278tll_closed c1278tlr_closed
theorem c1278trll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trll.values = true := by
  decide +kernel
theorem c1278trlr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trlr.values = true := by
  decide +kernel
theorem c1278trl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1278trll c1278trlr (by decide +kernel) c1278trll_closed c1278trlr_closed
theorem c1278trrl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trrl.values = true := by
  decide +kernel
theorem c1278trrr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trrr.values = true := by
  decide +kernel
theorem c1278trr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249663) c1278trrl c1278trrr (by decide +kernel) c1278trrl_closed c1278trrr_closed
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c1278trl c1278trr (by decide +kernel) c1278trl_closed c1278trr_closed
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 25110275217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0c037300d0cc373001000c03030cc0c000c1
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fc0cf3000fc00f300cc8c00e300ccc0f3
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 793475217
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc00f3303ccc00e00cc8000e300cc330d0c037300dcc0040030000043001003040032
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 8476675217
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3073001cf007330100cc03330000c00c30330c33330
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33373c0d0cc37330d0c037300dcc3040cc1cf3043c0d
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c38c00e33038030e0f0cb3c320c0cb3032030c80332
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c030fc0c3c00cf303cc0cf3330ccc333003ccccf3
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 21276675217
noncomputable def c1282tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3073301cfc0730010ffc33ff0cf0040ff00cfc333f000fc000300c3c330f030fc0cff0
noncomputable def c1282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3733cd03f3403cd0fc3730cd30f373c0dcc0343c0dcff0733c103f043fc10c034330d
noncomputable def c1282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1282tll c1282tlr
noncomputable def c1282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ccccc3330ccccf0e30c380f0e300ccc00e00cc80f320f0c83032cc0c80c32cf0c8cc0e
noncomputable def c1282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff03fff0fffc0ffcc0ff00ffcc3ff003fcc03f330fcc3f3303cc0cf333fcf00ff
noncomputable def c1282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1282trl c1282trr
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1282t⟩
theorem c1282tll_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tll.values = true := by
  decide +kernel
theorem c1282tlr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tlr.values = true := by
  decide +kernel
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1282tll c1282tlr (by decide +kernel) c1282tll_closed c1282tlr_closed
theorem c1282trl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trl.values = true := by
  decide +kernel
theorem c1282trr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trr.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1282trl c1282trr (by decide +kernel) c1282trl_closed c1282trr_closed
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 8479875217
noncomputable def c1283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0733010f0073c013f0043001cc0043030000c0c030cc0c0f001
noncomputable def c1283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xe3003800cd303340332cc0373c0d0030430c1cc304330d
noncomputable def c1283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62209) c1283tll c1283tlr
noncomputable def c1283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033cc0ccc30e000ccc0330f03b3c0ecc0380c0e33038030e
noncomputable def c1283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fc303c000fc003cc00f30cccc0f3330cc3c33cf0cc0cf3
noncomputable def c1283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c1283trl c1283trr
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c1283t⟩
theorem c1283tll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tll.values = true := by
  decide +kernel
theorem c1283tlr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlr.values = true := by
  decide +kernel
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62209) c1283tll c1283tlr (by decide +kernel) c1283tll_closed c1283tlr_closed
theorem c1283trl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trl.values = true := by
  decide +kernel
theorem c1283trr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trr.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c1283trl c1283trr (by decide +kernel) c1283trl_closed c1283trr_closed
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 14879875217
noncomputable def c1284tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc34f30dcc03400c1c0304330d3c007f030cc0073030000c030303c0c3f001
noncomputable def c1284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3323003b0332fc334033230cc830cdcc334c0cd0033700cdf0334f0cd
noncomputable def c1284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c1284tll c1284tlr
noncomputable def c1284trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3c33ccc0f33c0cff033f03ccc0330c0ccf00e0c03b300efc03b3033
noncomputable def c1284trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fc303f300ffc03fcc0fffcf3000ff3cf3f33cc3cf33f3cf003f
noncomputable def c1284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1284trl c1284trr
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1284t⟩
theorem c1284tll_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tll.values = true := by
  decide +kernel
theorem c1284tlr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tlr.values = true := by
  decide +kernel
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c1284tll c1284tlr (by decide +kernel) c1284tll_closed c1284tlr_closed
theorem c1284trl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trl.values = true := by
  decide +kernel
theorem c1284trr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trr.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1284trl c1284trr (by decide +kernel) c1284trl_closed c1284trr_closed
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 21279875217
noncomputable def c1285tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc033f0ccfc00ff0cc3c003f0000c000f00c3c0c3f0
noncomputable def c1285tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33301cf004fc010cc04f001cffc03001cc0043c01
noncomputable def c1285tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1285tlll c1285tllr
noncomputable def c1285tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc100f0733c103f0400c10fc073f013fc0730c1
noncomputable def c1285tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd00f34c3cdccf343f0dcc0373c0d0cc3730cd
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1285tlrl c1285tlrr
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62209) c1285tll c1285tlr
noncomputable def c1285trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03b300e03038cc0e00038c00ecff34033203cc8300e
noncomputable def c1285trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc330c0cf3033030cc003330c380f0e33c38c033
noncomputable def c1285trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c1285trll c1285trlr
noncomputable def c1285trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f30fcccff3000fcc0f3cf0ccc33333ccc0cf3
noncomputable def c1285trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff30ffc0fffc3ffc03ff003ff00ff303ff03ff
noncomputable def c1285trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52287) c1285trrl c1285trrr
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1285t⟩
theorem c1285tlll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlll.values = true := by
  decide +kernel
theorem c1285tllr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tllr.values = true := by
  decide +kernel
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1285tlll c1285tllr (by decide +kernel) c1285tlll_closed c1285tllr_closed
theorem c1285tlrl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlrl.values = true := by
  decide +kernel
theorem c1285tlrr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlrr.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1285tlrl c1285tlrr (by decide +kernel) c1285tlrl_closed c1285tlrr_closed
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62209) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trll.values = true := by
  decide +kernel
theorem c1285trlr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trlr.values = true := by
  decide +kernel
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c1285trll c1285trlr (by decide +kernel) c1285trll_closed c1285trlr_closed
theorem c1285trrl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trrl.values = true := by
  decide +kernel
theorem c1285trrr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trrr.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52287) c1285trrl c1285trrr (by decide +kernel) c1285trrl_closed c1285trrr_closed
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 2086275217
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33200ccb033230334f30dfcc37c0cd0cc3700c1cc0373001000c3303000307330d
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cf000fcf3cfccf30f3ccfcf3c33cfc0f3033ccc033300fbc03e303ccccf3
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 4646275217
noncomputable def c1287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0340c1c304cc133c0c0100c0c303cc0f01
noncomputable def c1287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc80320ccb33233343cdfc340cdc3373cd
noncomputable def c1287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1287tll c1287tlr
noncomputable def c1287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf33303cf0f30cfb33e03c803ec0fb033
noncomputable def c1287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc03c30f0fcf3f3003f30f
noncomputable def c1287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1287trl c1287trr
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tll_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tll.values = true := by
  decide +kernel
theorem c1287tlr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tlr.values = true := by
  decide +kernel
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1287tll c1287tlr (by decide +kernel) c1287tll_closed c1287tlr_closed
theorem c1287trl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trl.values = true := by
  decide +kernel
theorem c1287trr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trr.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1287trl c1287trr (by decide +kernel) c1287trl_closed c1287trr_closed
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 8486275217
noncomputable def c1288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c00330000c0c030cc0c0c330
noncomputable def c1288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0343cc1cf30730c1cc00400c10c3040cc1
noncomputable def c1288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1288tll c1288tlr
noncomputable def c1288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf8c03e00cf8c3cdccc34c0cd00f340332
noncomputable def c1288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333f00cf0333f000f303cc0cf3333cc00cf
noncomputable def c1288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1288trl c1288trr
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1288t⟩
theorem c1288tll_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tll.values = true := by
  decide +kernel
theorem c1288tlr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tlr.values = true := by
  decide +kernel
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1288tll c1288tlr (by decide +kernel) c1288tll_closed c1288tlr_closed
theorem c1288trl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trl.values = true := by
  decide +kernel
theorem c1288trr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trr.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1288trl c1288trr (by decide +kernel) c1288trl_closed c1288trr_closed
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 14886275217
noncomputable def c1289tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3700c1cc0373001000c03030cc0c000c1
noncomputable def c1289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccbc0cd00ccb00cd3cc37f30d00334c0cd
noncomputable def c1289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1289tll c1289tlr
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00fffcf3000ff3cf3f33cc3cf33f3cf0cf3f03cc0cf3300cfc332300fbc03e303ccccf3
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1289t⟩
theorem c1289tll_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tll.values = true := by
  decide +kernel
theorem c1289tlr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tlr.values = true := by
  decide +kernel
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1289tll c1289tlr (by decide +kernel) c1289tll_closed c1289tlr_closed
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 17446275217
noncomputable def c1290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc37300d0cc37330dcc00400c1000c330303c0c300c1
noncomputable def c1290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc80332c0cc8c332cc334303230337c0cd0c3373032
noncomputable def c1290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c1290tll c1290tlr
noncomputable def c1290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc0cf3c33ccccf3300ccc0f3f00f8303ecc0fbc0f3
noncomputable def c1290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff003ff00ff303ff003fcf3ccfcf3ff3ccc03f
noncomputable def c1290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c1290trl c1290trr
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1290t⟩
theorem c1290tll_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tll.values = true := by
  decide +kernel
theorem c1290tlr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tlr.values = true := by
  decide +kernel
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c1290tll c1290tlr (by decide +kernel) c1290tll_closed c1290tlr_closed
theorem c1290trl_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290trl.values = true := by
  decide +kernel
theorem c1290trr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290trr.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c1290trl c1290trr (by decide +kernel) c1290trl_closed c1290trr_closed
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 21286275217
noncomputable def c1291tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0cffc00ff00cfc333f033fc330f000fc0c0f0000c330300c3c0c3f0
noncomputable def c1291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33403cd0cc343f0d303343fc1cff0733c10030433c103f07300d
noncomputable def c1291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1291tll c1291tlr
noncomputable def c1291trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cc0cf303cf8cf3e300cc033203cc8cfcdccf340fcdcff34c03e
noncomputable def c1291trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffccfffc0ffcc3ff03fff00ff303fcc03f33fcf003f003fc03ff
noncomputable def c1291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1291trl c1291trr
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c1291t⟩
theorem c1291tll_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tll.values = true := by
  decide +kernel
theorem c1291tlr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tlr.values = true := by
  decide +kernel
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1291tll c1291tlr (by decide +kernel) c1291tll_closed c1291tlr_closed
theorem c1291trl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trl.values = true := by
  decide +kernel
theorem c1291trr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trr.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1291trl c1291trr (by decide +kernel) c1291trl_closed c1291trr_closed
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 809475217
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc03e300ccc0f3cc034330d000c33001003040332
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 8492675217
noncomputable def c1293tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc03c30cf0c03330cc0c00c30000c0c0300c0c0cc30
noncomputable def c1293tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c1cfc0400c10c3073c010fcc33f30cc0073301
noncomputable def c1293tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c1293tlll c1293tllr
noncomputable def c1293tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0d0cc37330d0fc37300dcf30733c1cff073c0d
noncomputable def c1293tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c32ccf373fcdcc0c8cccd3033730cd033373ccd
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1293tlrl c1293tlrr
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1293tll c1293tlr
noncomputable def c1293trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ecf3cb33f2cffcb30f2ccccb3f320c3c83cf2
noncomputable def c1293trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf330ccccf33303ccc03300cf8c33e33cf8cc33
noncomputable def c1293trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c1293trll c1293trlr
noncomputable def c1293trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0303f0c0f3303f000f30fcccff30003cc00f
noncomputable def c1293trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3333c03cf30f3ccf0f30c3c0f0fc3c3cc0cf
noncomputable def c1293trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197391) c1293trrl c1293trrr
noncomputable def c1293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1293trl c1293trr
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1293t⟩
theorem c1293tlll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlll.values = true := by
  decide +kernel
theorem c1293tllr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tllr.values = true := by
  decide +kernel
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c1293tlll c1293tllr (by decide +kernel) c1293tlll_closed c1293tllr_closed
theorem c1293tlrl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlrl.values = true := by
  decide +kernel
theorem c1293tlrr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlrr.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1293tlrl c1293tlrr (by decide +kernel) c1293tlrl_closed c1293tlrr_closed
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293trll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trll.values = true := by
  decide +kernel
theorem c1293trlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trlr.values = true := by
  decide +kernel
theorem c1293trl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c1293trll c1293trlr (by decide +kernel) c1293trll_closed c1293trlr_closed
theorem c1293trrl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trrl.values = true := by
  decide +kernel
theorem c1293trrr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trrr.values = true := by
  decide +kernel
theorem c1293trr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197391) c1293trrl c1293trrr (by decide +kernel) c1293trrl_closed c1293trrr_closed
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1293trl c1293trr (by decide +kernel) c1293trl_closed c1293trr_closed
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 21292675217
noncomputable def c1294tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3300103fc0cff00ffc0c3f00cfc330f0000c030f000fc333f0
noncomputable def c1294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34cfcd00f34c3cdccf34330d0fc373fc103f043fc1cc03730cd
noncomputable def c1294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1294tll c1294tlr
noncomputable def c1294trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ccc0f3300f80f3e33cfb33f20ffc80f32cc0c803320cfcb3ff2
noncomputable def c1294trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffccfffc0ffcc3ff03fff00ff303fcc03f30fcccff3003fc03ff
noncomputable def c1294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1294trl c1294trr
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c1294t⟩
theorem c1294tll_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tll.values = true := by
  decide +kernel
theorem c1294tlr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tlr.values = true := by
  decide +kernel
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1294tll c1294tlr (by decide +kernel) c1294tll_closed c1294tlr_closed
theorem c1294trl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trl.values = true := by
  decide +kernel
theorem c1294trr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trr.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1294trl c1294trr (by decide +kernel) c1294trl_closed c1294trr_closed
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 815875217
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ecc034330d00ccbf001000c330013c00400c1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33c0cff033303ccc033cc0f8f03efc0fb3033
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
