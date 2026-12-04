import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c1693M : Machine 4 := unpackMachine4 15397889297
noncomputable def c1693tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff0c0fc0c3f003fc330f0000c030300c3c003f0
noncomputable def c1693tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3030cccc33300cc0ffc33ff000330c0cc
noncomputable def c1693tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c1693tlll c1693tllr
noncomputable def c1693tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff30cfcc0ff300fcc30f3033ccccf330fcc
noncomputable def c1693tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff04cfc10ff040fc1cc00400c1c03070fc1
noncomputable def c1693tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1693tlrl c1693tlrr
noncomputable def c1693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c1693tll c1693tlr
noncomputable def c1693trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff403fdc0ff430fdcc0f400fdc03f730fd
noncomputable def c1693trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfb3ffd300c8cffdccff40ffdc3ff43ffd
noncomputable def c1693trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1693trll c1693trlr
noncomputable def c1693trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00ff0ffec0ff8c3fe03ff8cffe
noncomputable def c1693trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1693trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1693trrl c1693trrr
noncomputable def c1693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1693trl c1693trr
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1693t⟩
theorem c1693tlll_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlll.values = true := by
  decide +kernel
theorem c1693tllr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tllr.values = true := by
  decide +kernel
theorem c1693tll_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c1693tlll c1693tllr (by decide +kernel) c1693tlll_closed c1693tllr_closed
theorem c1693tlrl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlrl.values = true := by
  decide +kernel
theorem c1693tlrr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlrr.values = true := by
  decide +kernel
theorem c1693tlr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1693tlrl c1693tlrr (by decide +kernel) c1693tlrl_closed c1693tlrr_closed
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c1693tll c1693tlr (by decide +kernel) c1693tll_closed c1693tlr_closed
theorem c1693trll_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trll.values = true := by
  decide +kernel
theorem c1693trlr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trlr.values = true := by
  decide +kernel
theorem c1693trl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1693trll c1693trlr (by decide +kernel) c1693trll_closed c1693trlr_closed
theorem c1693trrl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trrl.values = true := by
  decide +kernel
theorem c1693trrr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trrr.values = true := by
  decide +kernel
theorem c1693trr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1693trrl c1693trrr (by decide +kernel) c1693trrl_closed c1693trrr_closed
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1693trl c1693trr (by decide +kernel) c1693trl_closed c1693trr_closed
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 15398049297
noncomputable def c1694tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff030fc033f0ccfc003f0000c03030cc0c303f0
noncomputable def c1694tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc330c0cc0c33000cc33fc03ff0cffc300cc
noncomputable def c1694tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c1694tlll c1694tllr
noncomputable def c1694tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fccc3f30cfcc0ff3333ccc0f30c3cc0cf300fcc
noncomputable def c1694tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f040fc1c3f0430c1cc00400c1c030730c1
noncomputable def c1694tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1694tlrl c1694tlrr
noncomputable def c1694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1694tll c1694tlr
noncomputable def c1694trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd303f430fdcc3f400fdcff04303dcc0f700fd
noncomputable def c1694trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f8c032000f83ffd03ff70ffd33ff73ffd
noncomputable def c1694trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1694trll c1694trlr
noncomputable def c1694trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00ff0ffec0ff8c3fe03ff8cffe
noncomputable def c1694trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1694trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1694trrl c1694trrr
noncomputable def c1694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1694trl c1694trr
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1694t⟩
theorem c1694tlll_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tlll.values = true := by
  decide +kernel
theorem c1694tllr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tllr.values = true := by
  decide +kernel
theorem c1694tll_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c1694tlll c1694tllr (by decide +kernel) c1694tlll_closed c1694tllr_closed
theorem c1694tlrl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tlrl.values = true := by
  decide +kernel
theorem c1694tlrr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tlrr.values = true := by
  decide +kernel
theorem c1694tlr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1694tlrl c1694tlrr (by decide +kernel) c1694tlrl_closed c1694tlrr_closed
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1694tll c1694tlr (by decide +kernel) c1694tll_closed c1694tlr_closed
theorem c1694trll_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694trll.values = true := by
  decide +kernel
theorem c1694trlr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694trlr.values = true := by
  decide +kernel
theorem c1694trl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1694trll c1694trlr (by decide +kernel) c1694trll_closed c1694trlr_closed
theorem c1694trrl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694trrl.values = true := by
  decide +kernel
theorem c1694trrr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694trrr.values = true := by
  decide +kernel
theorem c1694trr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1694trrl c1694trrr (by decide +kernel) c1694trrl_closed c1694trrr_closed
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1694trl c1694trr (by decide +kernel) c1694trl_closed c1694trr_closed
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 15398209297
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fc03fe30ffb30f2300c830f2000f80fc1cc00400c10c33000300c0c003f0cc33000fd
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 16675489297
noncomputable def c1696tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x117b8fdf20000007b8900001f7ee2424da807b44445d600006039758000180000000006024d3000018001160000601b858000180
noncomputable def c1696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c9a000f064000000320100003dc48040003f712015c9a01ee380045800396caa3801ef9711ce007be5ce73801ef970045c7ef96c
noncomputable def c1696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1877974957660) c1696tll c1696tlr
noncomputable def c1696trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x472e000163972680003020008000163aa8b800058e9370000f6b400247efdadaa2e000f6b51cb8003dade72e000f6b48b90f71fb5
noncomputable def c1696trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe738000efbdb540003befaa38000efbd1ce0003bef5c9a3dc6bf88b9000068f93700001638002007b5c60009f7ed7188b96e3f6bf
noncomputable def c1696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3971636790670) c1696trl c1696trr
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536886701) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b8ffefd807b1ee31fbc0018000), (unpackWindows 14 3 5 0x39ce239caa3926e39cba397aa2f26d48b92e4d0116daa00020000), c1696t⟩
theorem c1696tll_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tll.values = true := by
  decide +kernel
theorem c1696tlr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tlr.values = true := by
  decide +kernel
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1877974957660) c1696tll c1696tlr (by decide +kernel) c1696tll_closed c1696tlr_closed
theorem c1696trl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trl.values = true := by
  decide +kernel
theorem c1696trr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trr.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3971636790670) c1696trl c1696trr (by decide +kernel) c1696trl_closed c1696trr_closed
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536886701) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 16675649297
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1c3f0400c100004c001c0304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c03f000f803fec0ff80002c000800fd0ff073fc1c03f73002
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 16675809297
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f04cfc10030700c103f04c3f00c33003f0000c03030c0fc330cc
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c03f000f803fec0ffb00023000b00fdcff0400fd0000b3002
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 16676449297
noncomputable def c1699tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1120375b020b98000b9822600be74b00000079790000000006000448000180d552000060000075b9790
noncomputable def c1699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8000f2940000f2f2010000dcbc8040449bad86486b401e75535ad0079d540112000e1900000003201
noncomputable def c1699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1309160217940) c1699tll c1699tlr
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4c34005eb9e1ad0003ae7d6b4000eb9c898000058f86aa000137930580069f6226003756dc00200794be0008000123b5aa800048e4c16005f3375aa8003ca500086eb72948980006ead4c160000c0800275b94be
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2313510993061) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1bbd6e403c8017375a00180018000), (unpackWindows 10 3 5 0x35ad435a4c35ad561aa91304c1602240020000), c1699t⟩
theorem c1699tll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tll.values = true := by
  decide +kernel
theorem c1699tlr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlr.values = true := by
  decide +kernel
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1309160217940) c1699tll c1699tlr (by decide +kernel) c1699tll_closed c1699tlr_closed
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2313510993061) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 16676769297
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe300fc00fdcc008003e0c33000c1000c0303000fc00fc1
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 16677089297
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fc1c03040fc130f3003ccc0f3000c10c33303f030fc0f030000c0303000fc330cc
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff300fc00ffc0ff8303e00ff8c3fecc0c830fdcc3f400fd0ff073fc1c03f4003e
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 16677249297
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f000f803fef00c800fd300cb30320030730013c00403f0000c030300c3300fc1
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 16677409297
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe300fff032cc0c8f032000f800c103f0403f0000c030300c33000fd
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 16677889297
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f070fc10030430cccc33300c1c0330c3f00033003f0000c03030c0fc0c0cc
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003f300fcc3fe00ffb03fe000fc3032cc0c800fd0ff073fc1c03f4003e
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 16678369297
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f040fc1c3f0400c1c0f30c3ccc030730cc30fc030cc00fc000300c0c0f030c0fc003cc
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc00ffc03fcc3fe00ffb03fe300fc303ecc0c8003e0c3f73fc1003f700fdcc3f7303e
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 18467329297
noncomputable def c1706tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc00ff0ccfc3c3f00cfc0f3f0c0fc3f03000fc33030000c030303c0c0c3f0
noncomputable def c1706tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cc0cf3303cccc33003cc30f30fff0fffc03ff033fc3cff0cffc030cc
noncomputable def c1706tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c1706tlll c1706tllr
noncomputable def c1706tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c103f07ffcccff30ffcc00304cfccf3f300fcc3cf33f3ccc3f303fcc
noncomputable def c1706tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd3c3f7c0fdc03f4c0fd0c3f4ffc1fff043fc133f07cfc1cff0400fd
noncomputable def c1706tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1706tlrl c1706tlrr
noncomputable def c1706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c1706tll c1706tlr
noncomputable def c1706trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303ecc0f8c03effff4003ef00f83ffdcfff4cffd03ff70ffdf3ff4fffd
noncomputable def c1706trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f003300ff300333ffbcffe3c00fc3fe03ffb03fefc0f803fe30ffb0ffe
noncomputable def c1706trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1706trll c1706trlr
noncomputable def c1706trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffc0ffcf0ff0c3ff30fffc3ff00ff303fff03fcc0fcf03f003ffc0ff
noncomputable def c1706trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc3fff33fffcfffcfffff3ff03fff33fff0ffc33ff3cfff0fff
noncomputable def c1706trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50175) c1706trrl c1706trrr
noncomputable def c1706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c1706trl c1706trr
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1706t⟩
theorem c1706tlll_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tlll.values = true := by
  decide +kernel
theorem c1706tllr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tllr.values = true := by
  decide +kernel
theorem c1706tll_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c1706tlll c1706tllr (by decide +kernel) c1706tlll_closed c1706tllr_closed
theorem c1706tlrl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tlrl.values = true := by
  decide +kernel
theorem c1706tlrr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tlrr.values = true := by
  decide +kernel
theorem c1706tlr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1706tlrl c1706tlrr (by decide +kernel) c1706tlrl_closed c1706tlrr_closed
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c1706tll c1706tlr (by decide +kernel) c1706tll_closed c1706tlr_closed
theorem c1706trll_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706trll.values = true := by
  decide +kernel
theorem c1706trlr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706trlr.values = true := by
  decide +kernel
theorem c1706trl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1706trll c1706trlr (by decide +kernel) c1706trll_closed c1706trlr_closed
theorem c1706trrl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706trrl.values = true := by
  decide +kernel
theorem c1706trrr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706trrr.values = true := by
  decide +kernel
theorem c1706trr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50175) c1706trrl c1706trrr (by decide +kernel) c1706trrl_closed c1706trrr_closed
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c1706trl c1706trr (by decide +kernel) c1706trl_closed c1706trr_closed
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 20515329297
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc003043ff00c33033cc00fc033f0000c030300c3c00ff0
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff000f803fe003f403fd03ff40ffe
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 21795329297
noncomputable def c1708tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10e000dd10ea980037443aa716c5aa26a980716a8010f16c5aa26a9c5b16a8010e01c5aa00000071690000116c5a40ea980001800000000060004380001809aa60000600ea980716a8
noncomputable def c1708tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2362d89d010e00254e4002000389d000038b4804000362d201000838b6274ea9b62d7449aa6d8b5d126a98e2d744010e38b5d10ea98e2d744010ed8b5d100000003201
noncomputable def c1708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656839939908) c1708tll c1708tlr
noncomputable def c1708trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54d4d8b6334002000038e54d438b633553500038cd21d438b6334875362d8cd9aa6d8a54e4043b6295393aa6d8a54e4ea98e295399aa600254e40438e295399aa638a54e487500038cd
noncomputable def c1708trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x87745b14b754dd16c52dc87700714b721dc000123d537000048f54dc01c52dd53545b19a6000801c4ed953500719a654d4000269887500719a621d516c669800245b13b6
noncomputable def c1708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 581162764710) c1708trl c1708trr
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1007572522297) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22d880716c5a38b40018000), (unpackWindows 7 3 5 0x1354cea9aa6a21d4021c0020000), c1708t⟩
theorem c1708tll_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tll.values = true := by
  decide +kernel
theorem c1708tlr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlr.values = true := by
  decide +kernel
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656839939908) c1708tll c1708tlr (by decide +kernel) c1708tll_closed c1708tlr_closed
theorem c1708trl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trl.values = true := by
  decide +kernel
theorem c1708trr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trr.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 581162764710) c1708trl c1708trr (by decide +kernel) c1708trl_closed c1708trr_closed
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1007572522297) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 23075649297
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f400fd0030433cc0ff300fc10ffc033f003fc030f0000c0303000fc030cc
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff300fc03fe03ff8c0ff0ff0830c20cf080ffd00ff4c3fd33ff4003e
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 23075809297
noncomputable def c1710tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10e000dd30eaa800374c3aab38ce2a2aaa80738a8010f38ce2a2aaace338a8010e01ce2a00000073690000138cda40eaa8000180000000006000438000180aaaa0000600eaa80738a8
noncomputable def c1710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2467199d21d4000e754002000399d000039b4804000466d201000839c6674eaac67174caaab19c5d32aaa8e7174c010e39c5d30eaa8e7174c010f19c5d300000003201
noncomputable def c1710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931986282316) c1710tll c1710tlr
noncomputable def c1710trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x938cced8043800953a555538cea995550073aa621d538cea9800200733b655540002a98002000038e21d40002a9887546719d521d439c67555550e719d5555519c67548750073aa6
noncomputable def c1710trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8774e334c7555d38cd31c87700734c721dc000123d557000048f555c01cd31c043c66953a3aab19a54e8eaa8e6953aaaaa00254e80438e6953aaaaa39a54eaaaac66953a
noncomputable def c1710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1007840957754) c1710trl c1710trr
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926040021) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x271980738ce239c40018000), (unpackWindows 7 3 5 0x15554eaaaaaa21d4021c0020000), c1710t⟩
theorem c1710tll_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tll.values = true := by
  decide +kernel
theorem c1710tlr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tlr.values = true := by
  decide +kernel
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931986282316) c1710tll c1710tlr (by decide +kernel) c1710tll_closed c1710tlr_closed
theorem c1710trl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trl.values = true := by
  decide +kernel
theorem c1710trr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trr.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1007840957754) c1710trl c1710trr (by decide +kernel) c1710trl_closed c1710trr_closed
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926040021) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 23075969297
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe300fc00fd0c308003e0c33000c1000c0303000fc00fc1
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 23076609297
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1003f43fcc0c33033cc0030433f003fc030f0000c0303000fc03ff0
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03f00ff80ffe303fc003e00cf833c203ff430c20ff080f3e
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 23077249297
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8c03f003f430f2000f800c103f0403f0000c030300c330f03d
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 23077889297
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3c800c103f303fcc03f0430cc00f3003f0000c0303003fc033cc
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff003fcc0ff30ffc03fe03ff83ff20cfc80ff2000f8c03f
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 23078049297
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd00ff43fcc003040fc103fc030cc000c0303000fc033cc
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff000f803fe0c3c833f20ffc80ffe
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 23078209297
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe300fc00fd0c3c8003e0c33000c1000c0303000fc00fc1
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 24483329297
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f400fd0030433cc0ff300fc10ffc033f003fc030f0000c0303000fc030cc
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff300fc33c30ff0cc0ff03ff8003e00ff80ffd00ff4c3fd33ff430c3
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 24547329297
noncomputable def c1718tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10e000dd10eaa80037443aab19c66a2aaa80719a8010f19c66a2aaac6719a8010e01c66a00000071690000119c5a40eaa8000180000000006000438000180aaaa0000600eaa80719a8
noncomputable def c1718tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24e3389d21d4000e354002000389d000038b48040004e2d201000838ce274eaace33744aaab38cdd12aaa8e33744010e38cdd10eaa8e33744010f38cdd100000003201
noncomputable def c1718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931986282308) c1718tll c1718tlr
noncomputable def c1718trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x919c4ed8877000048f555519c6a995550071aa621d519c6a9800200713b655540002a98002000038e21d40002a988754e338d521d438ce3555550e338d5555538ce3548750071aa6
noncomputable def c1718trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x87746714cf555d19c533c87700714cf3aab38a54eeaaace2953b555c01c533ceaa8e2953baaaa38a54eeaaa800953b010e00254eceaa800953b010e38a54ec043ce2953b
noncomputable def c1718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466462897295) c1718trl c1718trr
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926039765) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x27198e338ce201c40018000), (unpackWindows 7 3 5 0x15554eaaaaaa21d4021c0020000), c1718t⟩
theorem c1718tll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tll.values = true := by
  decide +kernel
theorem c1718tlr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlr.values = true := by
  decide +kernel
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931986282308) c1718tll c1718tlr (by decide +kernel) c1718tll_closed c1718tlr_closed
theorem c1718trl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trl.values = true := by
  decide +kernel
theorem c1718trr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trr.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466462897295) c1718trl c1718trr (by decide +kernel) c1718trl_closed c1718trr_closed
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926039765) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 24867329297
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1003f43fcc0c33033cc0030433f003fc030f0000c0303000fc03ff0
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03f0cf0c3fc3303fc03fe03ff8033e03ff4003e03cf830c3
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 2) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 25123329297
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccc03f003f4003e00ff800c103f0403f0000c030300c330f03d
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 25507329297
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3300fc00fd000f803fe0c33000c1000c0303000fc00fc1
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 2595329397
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00fd000f803fe0c33000c1000c0303000fc00fc1
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 5347329397
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc300c3c00fd000f803fe0c33000c1000c0303000fc00fc1
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 5923329397
noncomputable def c1724tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeabb57edea004e80757a8eaba01d5ea004ed5fb7a8000001d5e4000055fb790000000006000448000180eaa600006000006dfb790
noncomputable def c1724tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1123abe1b3aab3f67c340112000e153aa98003854012c3a9f0d3aab0ea7c34eabbb7edea004b0007c34eaac001f0d004b3f67c34
noncomputable def c1724tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 21187508136) c1724tlll c1724tllr
noncomputable def c1724tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x559a01d4ef5566800038d0008000ea9496680753bd00003abc8040003f6f2010112fdbe1b3aa9bf6f86c0000000c804966800038d
noncomputable def c1724tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13afd9d587aae8007561013a3a9d587aae8ea75612754000eb355d50003acd559b57ecef4966edfb3bd559bb7ecef404e8007561
noncomputable def c1724tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 646080082877) c1724tlrl c1724tlrr
noncomputable def c1724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4031244859500) c1724tll c1724tlr
noncomputable def c1724trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x275401d6678002000048e275400026795d5000099e0008fdbf7d49d53f6fdf500083abf7d49d50eafdf557543abf7d55d53f6fdf5
noncomputable def c1724trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b7c2c9c0026dfb4be000801c2c9c00255f0b275755b7ee67800200754be275557ee6795d555fb99e2755b7ee67800255fb4be
noncomputable def c1724trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500286245278) c1724trll c1724trlr
noncomputable def c1724trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2755b7c2d3d5d50070b4f275557c2d3d5d555f0b4f012cfdbdb0faab3f6f6c3eaac000db0c04b0eaf6c3eaac3abdb0c9d50070b4f
noncomputable def c1724trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15d56cf8edb575553e3b6c0026cf8edb2755b3e3b6c00254f8edb000803e3b6c9d500f8edb575403e3b6c9d554f8edb
noncomputable def c1724trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500401044303) c1724trrl c1724trrr
noncomputable def c1724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20132673219) c1724trl c1724trr
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4032638121313) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36fdd5fb00eafdbc757bf671d4e001c0018000), (unpackWindows 8 3 5 0xeaba0277aab009657544ea80020000), c1724t⟩
theorem c1724tlll_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tlll.values = true := by
  decide +kernel
theorem c1724tllr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tllr.values = true := by
  decide +kernel
theorem c1724tll_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 21187508136) c1724tlll c1724tllr (by decide +kernel) c1724tlll_closed c1724tllr_closed
theorem c1724tlrl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tlrl.values = true := by
  decide +kernel
theorem c1724tlrr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tlrr.values = true := by
  decide +kernel
theorem c1724tlr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 646080082877) c1724tlrl c1724tlrr (by decide +kernel) c1724tlrl_closed c1724tlrr_closed
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4031244859500) c1724tll c1724tlr (by decide +kernel) c1724tll_closed c1724tlr_closed
theorem c1724trll_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trll.values = true := by
  decide +kernel
theorem c1724trlr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trlr.values = true := by
  decide +kernel
theorem c1724trl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500286245278) c1724trll c1724trlr (by decide +kernel) c1724trll_closed c1724trlr_closed
theorem c1724trrl_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trrl.values = true := by
  decide +kernel
theorem c1724trrr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trrr.values = true := by
  decide +kernel
theorem c1724trr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500401044303) c1724trrl c1724trrr (by decide +kernel) c1724trrl_closed c1724trrr_closed
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20132673219) c1724trl c1724trr (by decide +kernel) c1724trl_closed c1724trr_closed
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 2) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4032638121313) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 8995489397
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330fcc3fc0c0c3c300f033c033000c0c303cc03f0
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f0cf80fe0ff80020c080fd03043c10ff403e
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 8997249397
noncomputable def c1726tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33330cc0ffc33ff0cc03033f0ccfc33030000c0303000fc00ff0
noncomputable def c1726tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc30433c1cf00400c10c3073001030073fccccf303fcc0c0043c01
noncomputable def c1726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1726tll c1726tlr
noncomputable def c1726trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc8cf32300c8033230cc8c0fd03ff73fc103f043fc1003f4cffd
noncomputable def c1726trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f33c3cc00f00c3cc30f30ff80ffe300f8c0fe00ff8cffe
noncomputable def c1726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1726trl c1726trr
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c1726t⟩
theorem c1726tll_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tll.values = true := by
  decide +kernel
theorem c1726tlr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tlr.values = true := by
  decide +kernel
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1726tll c1726tlr (by decide +kernel) c1726tll_closed c1726tlr_closed
theorem c1726trl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726trl.values = true := by
  decide +kernel
theorem c1726trr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726trr.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1726trl c1726trr (by decide +kernel) c1726trl_closed c1726trr_closed
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 10277409397
noncomputable def c1727tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3eb3e5394c803fe01e64b00ffe53992cface01e53200004bb9180000000006000438000180face00006000000079690
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ff58f29c9d00003cb48040020003c9d7fd6000f2740000003201002a9ccbb600438003864010f99761900007723201
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2834509528) c1727tll c1727tlr
noncomputable def c1727trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xff80035c20001d869e4800200793b60001995aaf80024bb938e00019977354002000038e7fd60000e380000e1a792
noncomputable def c1727trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e9ccadfc0024bb0d1f001e3ccadfdff5a7323f6001e01c3fa8007cbb0fea7fd63cc8fd80020070d1f
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68692596162) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2196245748893) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xccbb2ee729c80794e643cca5d800704e523ca40018000), (unpackWindows 5 3 5 0x1ff001effac0020000), c1727t⟩
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tll.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlr.values = true := by
  decide +kernel
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2834509528) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trl.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trr.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68692596162) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2196245748893) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 15395329397
noncomputable def c1728tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10e000d8f2283800363c012335cd680048bd735a08a22f5cd682288cd735a0012201bd6800003d73590000135cd6422838000180000000006000438000180000001bd642288806f5a0
noncomputable def c1728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x488deb4318a2237ad0c404880034312450000de75114000379d8a22000d0c40000deb2010000b9ac806283ae6b64c8a0e37ad930043ae6b64c0000000c804002000379d
noncomputable def c1728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18133988940) c1728tll c1728tlr
noncomputable def c1728trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x445001bceb80023d733ae000801bceb8914000038e44500000e38914006f3ae4450b9ae7140022e6b9c52450b9ae7149140deb9c58a22b9ad0c40020deb9c5445037ae714002000038e
noncomputable def c1728trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9144d6c89f445135b227d1143d6c89f0008f5b227c9143d6c89f000935b227c002006c89f245001b227c9144d733ae4450f5cceb80024d733ae445135cceb9114006c89f
noncomputable def c1728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 623908434862) c1728trl c1728trr
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19510244401) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135cdeb9806f5cd637ac0018000), (unpackWindows 6 3 5 0x22888091445048a00020000), c1728t⟩
theorem c1728tll_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tll.values = true := by
  decide +kernel
theorem c1728tlr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlr.values = true := by
  decide +kernel
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18133988940) c1728tll c1728tlr (by decide +kernel) c1728tll_closed c1728tlr_closed
theorem c1728trl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trl.values = true := by
  decide +kernel
theorem c1728trr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trr.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 623908434862) c1728trl c1728trr (by decide +kernel) c1728trl_closed c1728trr_closed
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19510244401) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 16675649397
noncomputable def c1729tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330ff030303f000c0c3033c33f0
noncomputable def c1729tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f73c13f070c1000700103043c1
noncomputable def c1729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1729tll c1729tlr
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cff3fec3f83fe00fc03e3308fc2000b0fd0ff73fd30080fe
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1729t⟩
theorem c1729tll_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tll.values = true := by
  decide +kernel
theorem c1729tlr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tlr.values = true := by
  decide +kernel
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1729tll c1729tlr (by decide +kernel) c1729tll_closed c1729tlr_closed
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 16675809397
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f73c1c3043c13f04fcc3030ccccfc003030c03f03fc00c1
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33fcffb0fe0ff803fc0f8fc200f8c02000b00233080fe
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 16677089397
noncomputable def c1731tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ccfc03030cc3c33003f0000c03030fc0c0f00c
noncomputable def c1731tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323c3f7f0fd3c0c80fc13cf33f3cc0030400fd
noncomputable def c1731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1731tll c1731tlr
noncomputable def c1731trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f000f803fe0c0fcf3f23c3cbf0f20cfcbf3f2
noncomputable def c1731trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f00cfc333f3ccfc0f3f
noncomputable def c1731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1731trl c1731trr
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1731t⟩
theorem c1731tll_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tll.values = true := by
  decide +kernel
theorem c1731tlr_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tlr.values = true := by
  decide +kernel
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1731tll c1731tlr (by decide +kernel) c1731tll_closed c1731tlr_closed
theorem c1731trl_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731trl.values = true := by
  decide +kernel
theorem c1731trr_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731trr.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1731trl c1731trr (by decide +kernel) c1731trl_closed c1731trr_closed
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 16677249397
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8033f003f430f2000f800c103f0403f0000c030300c330f03d
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 16677409397
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0323c3f7f0fd03f07f3cc0030400fd0cf33f00c0c333f030000c0303000fc0f3cc
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f0fcfcff3f00cfcf03ffc0fc0f3ffc3f8f03e3c3fbf3f20cfc8f3f2000f803fe
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 16678369397
noncomputable def c1734tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040fc13cf33f0cc0cf33f3cc0c330f00cfc033f030000c0303000fc0f0cc
noncomputable def c1734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03efc0fbf3f20cfc8f3f2000f830f23c3c8f0323c3f7f0fdfc0cbf0f2
noncomputable def c1734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1734tll c1734tlr
noncomputable def c1734trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccfc0f3f0ccfff03f00cfcf33f0c0fcf3fefcff803fe3c3fbf0fe0cff8f03f
noncomputable def c1734trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3cffff3ff0fffff0ff00ffc30ff3fcffff3f3c3fc33ff
noncomputable def c1734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16191) c1734trl c1734trr
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1734t⟩
theorem c1734tll_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tll.values = true := by
  decide +kernel
theorem c1734tlr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tlr.values = true := by
  decide +kernel
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1734tll c1734tlr (by decide +kernel) c1734tll_closed c1734tlr_closed
theorem c1734trl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trl.values = true := by
  decide +kernel
theorem c1734trr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trr.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16191) c1734trl c1734trr (by decide +kernel) c1734trl_closed c1734trr_closed
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 18083329397
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1300f43fcc0c33033cc0030433f003fc030f0000c0303000fc03ff0
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc33c303ff830c30ff0ccffd000f8c3fd303f403fd03ff403fe
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 18147329397
noncomputable def c1736tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10e000d8f2283800363c012359d6680048be759a08a22f9d6682288d6759a0012201be6800003e75590000159d56422838000180000000006000438000180000001bd642288806f9a0
noncomputable def c1736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11140df3ac500093aceb140020df3ac52450000de75114000379d245037ceb140000deb20100013aac806283ceb36548a0e37cd950043ceb36540000000c804002000379d
noncomputable def c1736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18134021716) c1736tll c1736tlr
noncomputable def c1736trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x445159d4f38002006c89f4450f9d4f39114006f3ce2450f9d4f3891456753ce000959d4eb8002006f3ae0008f9d4eb8914000038e44513aceb14002000038e44500000e38914006f3ce
noncomputable def c1736trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x48ceb34338a233acd0cc0488df34330122000d0ce28880034338a2237cd0cc002566c89f245159b227c9143e6c89f445001b227c0023e6c89f4450f9b227d114566c89f
noncomputable def c1736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 623844444319) c1736trl c1736trr
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 623926524613) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d5f3aceb31be601bc0018000), (unpackWindows 6 3 5 0x22888091445048a00020000), c1736t⟩
theorem c1736tll_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tll.values = true := by
  decide +kernel
theorem c1736tlr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tlr.values = true := by
  decide +kernel
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18134021716) c1736tll c1736tlr (by decide +kernel) c1736tll_closed c1736tlr_closed
theorem c1736trl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736trl.values = true := by
  decide +kernel
theorem c1736trr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736trr.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 623844444319) c1736trl c1736trr (by decide +kernel) c1736trl_closed c1736trr_closed
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 623926524613) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 18723329397
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc033f003f4003e00ff800c103f0403f0000c030300c330f03d
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 25123329397
noncomputable def c1738tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc0cf000c0c303cc03f0
noncomputable def c1738tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff333cc3f33ccc03330cc33303cc
noncomputable def c1738tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1738tlll c1738tllr
noncomputable def c1738tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4fc1ff043c1c304cc1f3073c1
noncomputable def c1738tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3cf7f3d03f4cfd
noncomputable def c1738tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1738tlrl c1738tlrr
noncomputable def c1738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1738tll c1738tlr
noncomputable def c1738trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3f833efff403ec0fb33e
noncomputable def c1738trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cff330ccf3333ccc0f3
noncomputable def c1738trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1738trll c1738trlr
noncomputable def c1738trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccfc03fcfccff3ffcf03f
noncomputable def c1738trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1738trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c1738trrl c1738trrr
noncomputable def c1738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1738trl c1738trr
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tlll_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tlll.values = true := by
  decide +kernel
theorem c1738tllr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tllr.values = true := by
  decide +kernel
theorem c1738tll_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1738tlll c1738tllr (by decide +kernel) c1738tlll_closed c1738tllr_closed
theorem c1738tlrl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tlrl.values = true := by
  decide +kernel
theorem c1738tlrr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tlrr.values = true := by
  decide +kernel
theorem c1738tlr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1738tlrl c1738tlrr (by decide +kernel) c1738tlrl_closed c1738tlrr_closed
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1738tll c1738tlr (by decide +kernel) c1738tll_closed c1738tlr_closed
theorem c1738trll_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trll.values = true := by
  decide +kernel
theorem c1738trlr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trlr.values = true := by
  decide +kernel
theorem c1738trl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1738trll c1738trlr (by decide +kernel) c1738trll_closed c1738trlr_closed
theorem c1738trrl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trrl.values = true := by
  decide +kernel
theorem c1738trrr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trrr.values = true := by
  decide +kernel
theorem c1738trr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c1738trrl c1738trrr (by decide +kernel) c1738trrl_closed c1738trrr_closed
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1738trl c1738trr (by decide +kernel) c1738trl_closed c1738trr_closed
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 35329457
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff8f03d003f4003e0c3f000c1000c0303000fc00fc1
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 99969477
noncomputable def c1740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07ffc0ff33fc3ff00c1
noncomputable def c1740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1740tll c1740tlr
noncomputable def c1740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7c02f3f43fd03f70fd33f73fd
noncomputable def c1740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1740trl c1740trr
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1740t⟩
theorem c1740tll_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tll.values = true := by
  decide +kernel
theorem c1740tlr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tlr.values = true := by
  decide +kernel
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1740tll c1740tlr (by decide +kernel) c1740tll_closed c1740tlr_closed
theorem c1740trl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740trl.values = true := by
  decide +kernel
theorem c1740trr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740trr.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1740trl c1740trr (by decide +kernel) c1740trl_closed c1740trr_closed
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 163969477
noncomputable def c1741tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1741tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc100040c1cff0ffcfff30c1
noncomputable def c1741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1741tll c1741tlr
noncomputable def c1741trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbffd000bc020ff73fdc3f4cfdf3f4ffd
noncomputable def c1741trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cffefff8003f3f83fe03fb0fe33fb3fe
noncomputable def c1741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1741trl c1741trr
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1741t⟩
theorem c1741tll_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tll.values = true := by
  decide +kernel
theorem c1741tlr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tlr.values = true := by
  decide +kernel
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1741tll c1741tlr (by decide +kernel) c1741tll_closed c1741tlr_closed
theorem c1741trl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741trl.values = true := by
  decide +kernel
theorem c1741trr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741trr.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1741trl c1741trr (by decide +kernel) c1741trl_closed c1741trr_closed
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 227969477
noncomputable def c1742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1fff00c10ff33fc3ff30c1
noncomputable def c1742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1742tll c1742tlr
noncomputable def c1742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbffd000bc020ff73fdc3f4cfdf3f4ffd
noncomputable def c1742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cffefff8003f3f83fe03fb0fe33fb3fe
noncomputable def c1742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1742trl c1742trr
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1742t⟩
theorem c1742tll_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tll.values = true := by
  decide +kernel
theorem c1742tlr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tlr.values = true := by
  decide +kernel
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1742tll c1742tlr (by decide +kernel) c1742tll_closed c1742tlr_closed
theorem c1742trl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742trl.values = true := by
  decide +kernel
theorem c1742trr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742trr.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1742trl c1742trr (by decide +kernel) c1742trl_closed c1742trr_closed
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 291969477
noncomputable def c1743tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1743tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1fff00c10ff33fc3ff30c1
noncomputable def c1743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1743tll c1743tlr
noncomputable def c1743trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbffdf00803e0ff73fdc3f4cfdf3f4ffd
noncomputable def c1743trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033ffbffe000c3fec3f8cfef3fb3fe
noncomputable def c1743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1743trl c1743trr
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1743t⟩
theorem c1743tll_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tll.values = true := by
  decide +kernel
theorem c1743tlr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tlr.values = true := by
  decide +kernel
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1743tll c1743tlr (by decide +kernel) c1743tll_closed c1743tlr_closed
theorem c1743trl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743trl.values = true := by
  decide +kernel
theorem c1743trr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743trr.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1743trl c1743trr (by decide +kernel) c1743trl_closed c1743trr_closed
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 419969477
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb003f3f83fe3ffbc3e03fbc0233f7cfd00f8cfe
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
