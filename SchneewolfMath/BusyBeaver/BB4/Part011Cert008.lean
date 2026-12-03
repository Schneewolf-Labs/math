import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c269M : Machine 4 := unpackMachine4 2049889287
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333003cc0cc3000cc0c330300c03030330000000030000030030c0
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c040001c00073001ccc30c0cc0c033300c0cc30cccc
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333d000c8033dc0cf4c33dc00f4c03d0cc073301000f7303d
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000fc0c3cc033303ccccf3033cb0cf2003cb00f2303c8ccf2
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 4609889287
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333003cc0cc3000cc0c330300c03030330000000030000030030c0
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c040001c00073001ccc30c0cc0c033300c0cc30cccc
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333d000c8033dc0cf4c33dc00f4c03d0cc073301000f7303d
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000fc0c3cc033303ccccf3033cb0cf2003cb00f2303c8ccf2
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 5889889287
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300ccf300300c333000cc0c33003cc00c30300c03030330000000030000030330c0
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c04c301cc00700010c0040301333300cccc333300ccccc3000cc303300001
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f2cccf4c33d0ccf4003200cf4303dcc0f7003dccc04003d300f7033d
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f030f0003c0cf3333cf000f003cc0033300cf0cf2303c80cf2333c8c0f3
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 8449889287
noncomputable def c272tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22642f574b00006619810226401574b08996615d2c000001660413258059810000000004016438000100011200004000007599810
noncomputable def c272tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12e4805ef584b92000bd612e48b30f584b93ecc3d60044fbd98382265ef574b00448bd983801130f660e0044e61d648
noncomputable def c272tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590897569068) c272tlll c272tllr
noncomputable def c272tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22642f599a0044fb30964226401599a089966166680112000a590044c3ac9644b922f7bd612e4c3def584b93ef7bd600448b30964
noncomputable def c272tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x243acca500010cc08064b20002c9d0008000b2940000b302012265ef599a13258000201000000088040003330201
noncomputable def c272tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590897571432) c272tlrl c272tlrr
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298395164504) c272tll c272tlr
noncomputable def c272trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c96000ab940448acc74901130b31d24044facc749225d0f7b2948977bdeca5225c017b294897661eca5225c2f7b2948990b30ead
noncomputable def c272trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89700564b24c97ecc2bd64b2000038200080001229325fbdeae54c97987ab953258bdeae54c970f7ab953258b30af5
noncomputable def c272trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1315736775397) c272trll c272trlr
noncomputable def c272trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22642f6570c899000058b226598756cc89900595c30008016530800275994c2225c2f592c889743d64b2225def592c800266194c2
noncomputable def c272trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x132d7bdeb574cb5987ad5d32d0bdeb574cb50f7ad5d32d7b30b572265ef6570d32d0002b574cb42cc2d5d32d005eb57
noncomputable def c272trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590897583555) c272trrl c272trrr
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590396613810) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 666045605) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x3def43de17bd987802f661df7b30f645ece619eb320167deb43d617ad985802b7b3016610eb00010000), (unpackWindows 7 3 5 0x44c8897264b011325900020000), c272t⟩
theorem c272tlll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlll.values = true := by
  decide +kernel
theorem c272tllr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tllr.values = true := by
  decide +kernel
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590897569068) c272tlll c272tllr (by decide +kernel) c272tlll_closed c272tllr_closed
theorem c272tlrl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlrl.values = true := by
  decide +kernel
theorem c272tlrr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlrr.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590897571432) c272tlrl c272tlrr (by decide +kernel) c272tlrl_closed c272tlrr_closed
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298395164504) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trll.values = true := by
  decide +kernel
theorem c272trlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trlr.values = true := by
  decide +kernel
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1315736775397) c272trll c272trlr (by decide +kernel) c272trll_closed c272trlr_closed
theorem c272trrl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trrl.values = true := by
  decide +kernel
theorem c272trrr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trrr.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590897583555) c272trrl c272trrr (by decide +kernel) c272trrl_closed c272trrr_closed
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590396613810) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 666045605) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 9729889287
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc0cf3030cc0cc3000cc03330300c03030330000000030000030030c0
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc07030130007300133004cccc00007330ccc030330c303330001
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcb0032c0cf4c33dcccf4c03dcc0f4003d0cc073301c00f4033d
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc003f030f300ccc0f3333cc0cf2c33cb00f2c0cc800f2303c8ccf2
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 11009889287
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x44fbd9648011398759208997bd5d2c226598574b089943d5d2c01130f659213258059810000196660400448000100000000004016438000100000001660400007599810
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92c8000b2740020002ca5000000088040000b302010000ccc0804044fb2c96401130eb2591327fbdef584c9f987bd61327c3def580112000a5913258000201
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316284993368) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8000122800200594c24c97ef7ab953258b30af592c80000e088997bdecbd4c97987ab94899661ecbd00090eb32948990b30ead22650f7b2f5325c3deae5
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cb50f7ad5d32d7bdeb57226598756cd32d0b30b574cb5987ad5c899000058b22650f656cc89943d67ea0009d66530889966167ea2265ef59fa88997bd95b3
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 643404994) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 666029221) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3def43decc3d9877decc3d9eb33966402c8b308759ecb00010000), (unpackWindows 6 3 5 0x899264b011325900020000), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316284993368) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 643404994) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 666029221) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 12289889287
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0cc3000cc00f30000c0000003000cc00030c0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc040001cc004c0cccc030330cccc30cccc
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2cccf40032300c8033d000f4c03dcc0f4c33d
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c3cccf3c003ccc33033c8ccf2300ccc0f3
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
