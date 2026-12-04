import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c362M : Machine 4 := unpackMachine4 779188427
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf031fc0c43031000c70031cc0c7f0003c030300000003c0003c003f00c
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc000800c23c0f7f03d0000b003d0c0f7f0f1cc3c4f0f1000f7303d
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330ce3c33bc0cec0338c0ce0c338c00ef0038000e3030bc0c2c003800ce
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff333f0ccc3333ccccc0333c0cccc033000cf0033f00ccc333
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 788788427
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033003c03c0000030003000300
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0cfc33c0cc300cc0f30030c
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 192) c363tll c363tlr
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccccef3380c23cf7f3d033bc3d00f4c3dfcc7c310cc4f3133c433d
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 192) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 791988427
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3100c4c31f030cc0f303f0cfc033003c00c000003000f0030c0
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf338333033bf3d0308cce0cf4c3df0f4cf13cc7f3100f4f3d
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 795188427
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc03c03f00c303c0000030003003300
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7f3133c7c31fc3003130c4f31
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30380c20038002f0f4f3dfcf4302
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcce00cc0ce0c38f0efc38cce
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 804788427
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f03003130c7c0000030003000c0c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccfef3f80c200f4c3df0f40fe
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 807988427
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003003c0c
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccfef3f80c200f4c3df0f40fe
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 820788427
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc00c20c3f8003d3c0c430f13c0f403cc3c03000ccfc0000000f00003000000300031
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 823988427
noncomputable def c369tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x336d000ab4cd5b4002ad3331c800ab4cb6ac00014a009c800ab4cd472002ad32da680005284e6c00014a139680005280000000040000280005088e5a00014a239b0000528
noncomputable def c369tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd472a9d6dd336d2a75b74b6addaf755009caa75b74cc72a9d6dd2dab4ebdd544e6ddaf755139b4ebdd548e6c054f552dab0153d548e6d3af755239b76bdd54
noncomputable def c369tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1347278945620) c369tlll c369tllr
noncomputable def c369tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa9d7a9400057b5ea50012054f264004cebdc990013daf726756d57b5b7400000008a0751cd7b5b7402735ed6dd331cd7b5b74cdb55ed6dd0000000a995
noncomputable def c369tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e63daf72e6398f6bdcb94e633af72e6398cebdcb9b6a33af72e53988153cb98e62054f2e736d000a9b5cc72002a6d751c800a9b5d5b4002a6d6da88153cb9
noncomputable def c369tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42010192309) c369tlrl c369tlrr
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3671436254068) c369tll c369tlr
noncomputable def c369trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2720029b6731c800a6d9d4735ed7b1736d57b5ec5d5b55ed7b1756d2a75ec502735ed7b1751caa75ec50272a9d7b1731caa75ec5cdb4a9d7b1731cd7b5ec5
noncomputable def c369trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e633af6b9a398cebdae68e62054eb9ada88153ae600133af6b9800076bd3020012054eb980000153302cdb40029b6756d000a6d900013af4c093988153ae6
noncomputable def c369trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3649782720217) c369trll c369trlr
noncomputable def c369trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e6ddaf5daa39b76bd76a4e6d3af5daa39b4ebd76ab6ad3af5da939b015376a8e6c054ddaa398f6bdae60013daf6b99398f6bdae6b6a3daf6b9adab015376a
noncomputable def c369trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcdb55eba36f56d57ae8db02735eba36f31cd7ae8dbd4735eba36f51caa6e8dbcdb4a9ba36c09caa6e8db0000a99920c00057a6483cc72a9ba36f56d2a6e8db
noncomputable def c369trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3138403424106) c369trrl c369trrr
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3137690393318) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3137732336825) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1daf675ed7b554ea054c0050000), (unpackWindows 13 3 5 0x6adacdb5a8e731c8139b6ad1cd939b5b518e629cc40048000), c369t⟩
theorem c369tlll_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tlll.values = true := by
  decide +kernel
theorem c369tllr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tllr.values = true := by
  decide +kernel
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1347278945620) c369tlll c369tllr (by decide +kernel) c369tlll_closed c369tllr_closed
theorem c369tlrl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tlrl.values = true := by
  decide +kernel
theorem c369tlrr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tlrr.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42010192309) c369tlrl c369tlrr (by decide +kernel) c369tlrl_closed c369tlrr_closed
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3671436254068) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trll_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trll.values = true := by
  decide +kernel
theorem c369trlr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trlr.values = true := by
  decide +kernel
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3649782720217) c369trll c369trlr (by decide +kernel) c369trll_closed c369trlr_closed
theorem c369trrl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trrl.values = true := by
  decide +kernel
theorem c369trrr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trrr.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3138403424106) c369trrl c369trrr (by decide +kernel) c369trrl_closed c369trrr_closed
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3137690393318) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3137732336825) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 827188427
noncomputable def c370tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xa1c00069a0f8c001a483d86a7a170f61fb685c24f00a50d093e75d8440000000800014000a083d400048a093ed5d844
noncomputable def c370tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2fac069c9cae07eda1f18a0069c9c82801a7272b81a9e87ca2300069a2b8c001a68a206a7a1f2881fb687c
noncomputable def c370tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 186562648680) c370tlll c370tllr
noncomputable def c370tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x25744f190000021404000028d1500928d3c660a2d7e0b48289df82d2fae77e0b4628b5f82d2faed7e0b4
noncomputable def c370tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x28bda9eb9182801a9e36fac06a78d3ef6a7ae4493c06a78d62801a8dc60a006a371beb01a8dc58a006a78d
noncomputable def c370tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39661642577) c370tlrl c370tlrr
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 105804980404) c370tll c370tlr
noncomputable def c370trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x25fb573e0009d74498002d5d1260096a75cf8000a346023ef7edae468bdfb6b91aef7edae44001744602
noncomputable def c370trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xfbdfb5fae3ef6a77eba8bda9dfaeaef6a77eba881fb64a2a206a7928ab81a9e4a23d87ed928ab81fb64a2
noncomputable def c370trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 66063033506) c370trll c370trlr
noncomputable def c370trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2faed7edbe24fb5fb6f98a2d7edbe828b5fb6fa0a277edbeaef7ed7eb893e77edbe6289dfb6fafae77edbe
noncomputable def c370trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2faed92f83beb9e4be0d8a2d92f83828b64be0d8a2792f83000446240c93e792f6324fb64bd8e0a2792f83
noncomputable def c370trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 13732099) c370trrl c370trrr
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 174986059694) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187865623441) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 6 0x7ed6a7b5f9df01ab579d75d128d00a000), (unpackWindows 12 2 6 0xaefa2f3efbeb828628ae0a203d824f009000), c370t⟩
theorem c370tlll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlll.values = true := by
  decide +kernel
theorem c370tllr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tllr.values = true := by
  decide +kernel
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 186562648680) c370tlll c370tllr (by decide +kernel) c370tlll_closed c370tllr_closed
theorem c370tlrl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlrl.values = true := by
  decide +kernel
theorem c370tlrr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlrr.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39661642577) c370tlrl c370tlrr (by decide +kernel) c370tlrl_closed c370tlrr_closed
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 105804980404) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trll.values = true := by
  decide +kernel
theorem c370trlr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trlr.values = true := by
  decide +kernel
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 66063033506) c370trll c370trlr (by decide +kernel) c370trll_closed c370trlr_closed
theorem c370trrl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trrl.values = true := by
  decide +kernel
theorem c370trrr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trrr.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 13732099) c370trrl c370trrr (by decide +kernel) c370trrl_closed c370trrr_closed
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 174986059694) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187865623441) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 3329588447
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc3c4cf1f3c4031c0c4c0c0000c00f0300f1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff330c3f30f0ccf333c308cc2f308f33
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 4609588447
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bcf100f703d00c70310000c00f030cf1
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fccccf33330bcc20ccff33
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 9729588447
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x45d2da54e680001aa40048151c9900000008a04000000a8950012e96f26734ec6d1b380272002a9100028000508000000004033468000100cd3a0146ce009cc5d2a6c
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1228ba59c004da2e96702731b45d480002a2648300012d9920c00001513020000e96cc0939a0a368f54e6828bbb2539a5a2eec94e6968da3d409c8051752
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1347009128629) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x74b768d851b45d28da20544028da2e145c00280010000), (unpackWindows 4 3 5 0x2729cd00048000), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1347009128629) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 16129588447
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bcf100f703d00c70310000c00f030cf1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fccccf33330bcc20ccff33
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 17409588447
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bcf100f703d00c70310000c00f030cf1
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fccccf33330bcc20ccff33
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 22529588447
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1174f2940006dd3ca50000002a2540048151b990012e9e6e6409bc5d3a64026fb74e990002800050800000000402f468000100026e002a9100000002281
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1228ba77c004bb6e9df026fb76dd480002a2648300013c9920c0003a79302026e0145d4937a3b6edcd4de8000a2d537a0a2edcd00000544c0809bc5db752
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338419185321) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdbb7176dd3cedd38ba60544028bb6e145c00280010000), (unpackWindows 4 3 5 0x26e9bd00048000), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338419185321) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 772788467
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300310c0c7f00cf0030f00c000c4000cc0030f000000003000fc000c00c
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x2c0008f03d0c0f7303dfc0f7f0f1000f730f1fc0c430f13c3c7003d
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ce000cf30cef033830ce3c33800cec0338c0c20030b00c2f0308c0ce
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff333f0ccc3333ccccc0333c0cccf033300cfc033fc0ccc333
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 779188467
noncomputable def c378tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f1cc3c73031c00c43031fc0c4f00cfc030f000000003000fc0000031
noncomputable def c378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c23030bc0020000b00020030b303d3c0f7003dfc3c4003d0c0f7f03d
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c378tll c378tlr
noncomputable def c378trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ce000cf30cef033830ce3c33800cec0338c00e0003b000ef0038c0ce
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff333f0ccc3333ccccc0333c0cccf033300cfc033fc0ccc333
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c378t⟩
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tll.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tlr.values = true := by
  decide +kernel
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trl.values = true := by
  decide +kernel
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 788788467
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c7f3133c40313c33f0cf0c7c0cfc03cc00c000003003c003c0030c
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3333cccc33333bccef0cf0c2cc080c2fcf4c3df0f4f3dc0080ce
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 791988467
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf4cf1f3c433100c7c31fcc7c0c3303cc03c000003003c00fc03f0c
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3333cccc33333bccef0cf0c2cc080c2fcf7c3d0cf4f3dc0080ce
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 795188467
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7c0cfc300313c03f000000c00f003cc0
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf7cf13cc7f3133c403d
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e030b0c2c008302cc0800e
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccc0330338ccef338c33
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 804788467
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c7c3133c4c0c0000c00f003c0c
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3f8c33f0cc0fef0f70020308cfe
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 807988467
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c4cf100f7c0c0000c00f000031
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc33f0cccfec0080c203fbcfe
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 820788467
noncomputable def c384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf033f0c0f00fc0ff03f003303c000000c003c03cc0
noncomputable def c384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7f3133c7cf100c7c310f30fccff30331
noncomputable def c384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c384tll c384tlr
noncomputable def c384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c2c0fb302030b0c23cf7f3d30f7c3d0cf7002
noncomputable def c384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc33f0cc333f3f83fe03fb0fe33fb3fe
noncomputable def c384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c384trl c384trr
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384tll_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tll.values = true := by
  decide +kernel
theorem c384tlr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tlr.values = true := by
  decide +kernel
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c384tll c384tlr (by decide +kernel) c384tll_closed c384tlr_closed
theorem c384trl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384trl.values = true := by
  decide +kernel
theorem c384trr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384trr.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c384trl c384trr (by decide +kernel) c384trl_closed c384trr_closed
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 823988467
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff33c0c0000c00f000ccc
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f4ff133c7cf10fc7ff1
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fb03e03f80c23ff7ffdc0083c2
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc33f0ccffef3f83fecffbffe
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 772788487
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3dcc3c7f0f1cc0c700310c0c430f1fc033000c3c030f000000003000000300031
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f333f0cccf33300ccc0033f00cf0333c033bc0c20033800c20c0f7303dc030bc0ce
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 775988487
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf730310c3c7f0f13c033f00c0000030003c0000031
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccfc03300cccf333f030800ce0c0f7303d0030bc0ce
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 779188487
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0f7003d0c0f7f0f10c3c730f1000f43031000c700313c03000000c000f000fc0333031
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccfc3333cccc0333c00cfc033c0ccfc0ce0033b00ce0003800c2c030bc0c2c00380033
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 788788487
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30033003cc00f0c00f000fc000000030003c0000300
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1cf0c733310c3c730313f030f30c000c40c31
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30b3c3d0ccf7333dcc0f40c3dcf3c4003d0c0f43c3d
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf300ccfc333f03cfc033f03380ccef333bcc33
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3f00), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 791988487
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x964245a44f400094527d91900001a4527c940000000291150000000021405950d000091150002402916464964f5da5da802593c00916a00964f45a5da8000964000a511000000000020050d1400000800000500000a0800965a45251f1950d00000501
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x259517691752c965400000d2b259511691752c00002911890325951169781d896545da5e0760000127c6240c000945a4526600001149f180896540024603600965a5e03d45951d0916974565475a5da5d14025909180f51000000291180800095da45266
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2583044723005) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1149f69768245a5da5d169769149769145a44029100244000a000080000), (unpackWindows 5 3 6 0x25925951950d000240000), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2583044723005) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 798388487
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1000c730310c3c4f00c0000030003c003f00c
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f333f00cc03333cccc00ce0c0f7303d0030bc0ce
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 804788487
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f13c0300031cc0c4300c0000030003c003300c
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f03f8c033f00cc00fe0c0f7303d00308c0fe
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 807988487
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f03fbc03300308303dcc0f400fe0c3c40031cc0c4f0000000030003c030003d
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 820788487
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00c3cf003fc03ff0003c00000030003c00033c0
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f4003d0c0f430f1000c7303103cc43cf1
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfecfff400c20330b3cfd0fcf73f3dcc3f733fd
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcc0333f0fcfcffe033fbccfef0ffbc033
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 769588527
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccf100f40c23033c0c0000c000030031
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 772788547
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccc03d30f40c2f0300310000c000030cf1
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 775988547
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3d03080ce00c4cf10000c00f03003d
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 779188547
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303380330308c3d000800e33c403130c7c000000c00f03003d
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 788788547
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0cccc3d33c403d030bc0cfc303000000c003c00031
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 791988547
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303080ce30f4cf100f433d00c7c0cfc30f000000c003300331
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 795188547
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7c0cfc300313c03f000000c00f003cc0
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303080ce00ccf3d33c403d30f4302
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 798388547
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3d03080ce00c4cf10000c00f03003d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 804788547
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0ccc03d30f40c2f0300310000c003030cf1
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 807988547
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3d03080fe00c4cf10000c00f03003d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 820788547
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc33003c00000c003c00fc0
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3d03080fe00f4c3d0cc4cf13fc433d
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 823988547
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303080fe30f43f100f433d00c7f0c3330f000000c00f030cf1
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 827188547
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7cccff33c0c0000c003c03f0c
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c203f8f3d3fc403d30f40c2
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 830388547
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7fcc00c4cf1f033f0c0000c003c03ccc
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303f83fe0cccffd30f4f3d33f40c2
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 772788567
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c7c0c00c7c000003000300000c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0ce00cc0c200f4c3d0008c0e
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 779188567
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f10c3c730f13c0c43031cc0c7f031000c4f00cfc030f000000003000fc0030031
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xe3030bc0c200308c002f000b00c200008f03dfc0f4303d000f7003dcc0f70002
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c33bf0ce0c338c0cef033b30ce00338f00efc038300e3003bc00ecc03b00ce
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccff3330ccccc333f0ccf333300cccf033fc0cc3033300cfc033cc0cf0333
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 788788567
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c00c7cc00033c0c0c00f000000c00f003f00
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccc0c230380ce30f4f3d3cc4cf100f4002
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 791988567
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300f40c230380310000c00f030cf1
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 795188567
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc7c0cfc300313c03f000000c00f003cc0
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccc00e30380ce000830200f4c3d3cf40c2
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 804788567
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f833300f8c3d0308c3e33c7c0c00c7c000000c00303003d
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 807988567
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c3133c7c0c0000c00f000031
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccfef3fbc3ef0f40c230f80fe
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 820788567
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc7cccff33f0cff03c0c03303c03303cc03c000003003c00fc00fc0
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303f803330f83020308f3e0cf403d30f4cf10cc4f313fc4f3d
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 823988567
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7cccff33c0c0000c003c03f0c
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc3e3cf80c23fc403d03f43c2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 827188567
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7cccff33c0c0000c003c03f0c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf3e03f83c23fc403d0308c3e
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 3329588587
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c200f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3ff33003f333f3083333ccf00f
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 9729588587
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f40c20ccc0310000c00f030cf1
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 17409588587
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc02030833300c4cf10000c00f03003d
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 21249588587
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03d030833303300310000c00f030cf1
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 22529588587
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7cccff33c0c0000c003c03f0c
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc0c23fc403d03f43c2
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 779188627
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f1c00c43031cc0c4f03cfc0f0f000000003000fc0000031
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0308c0c20000b00020030b303d3c0f7003dfc3c4003d0c0f7f03d
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33bf0cef033830cecc33800cec0338c00e0003b000ef0038c0ce
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fcccfc3330cccf333300ccf0333c00ccc033f00ccc333
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 788788627
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cf303c3c0cf0f00fc03c000000c000c00cc0
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33833303080ce333833d3cf4c3d33c403df0f7f3d
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 791988627
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7cc0f0f3f3c3c03f000000c00f000cc0
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0ccc0c20338cce0cf4f3d00f4c3df0f7f3d
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 795188627
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d3cc403130c4cf1f0f3f00f303c000000c003c03f3c
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f3380330338f0efc38ccef03800e3038302fcf4002030830e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 804788627
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33333fbcfe0308c3df0f40fe33c7c3c00c7c000000c0030f003d
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 807988627
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f833303fbc3d0308cfe00f403133c7c000000c00f0f0c3d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 820788627
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff3f3cff03c3c33f03c03303cc03c000003003c00fc00fc0
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33333fbcfe0308f3dfcf40fef0f403d30f4cf100c43313fc433d
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 823988627
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff100f4cf1fff00310fc4cfcf3f3c000000c00f0f0ffc
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0ccc3fe33fbcfe3ff80c20f08ffdf0f43fdfff40fe
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 827188627
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf403133c4ff1f0f3cfc0000c00f003ffc
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffe03f8cfef0f40c20f0bcfe
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 772788647
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03c000c4c03cf00f0f03cfc000003c0000030003c003003c
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f7f0f1000f7003d0c3c730f10c0c73031fc0c4f0f1
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ce0c33800cec0338c0cec0308c0c23c0f7f03d0030bc0c2
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccc3333cccccf333c0cccc3333c33bf0ce00ccfc333
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 779188647
noncomputable def c434tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c430f1c00c43031cc0c4f03cfc0f0f000000003000fc0000031
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30b00c2fc0f40002c0008303dcc0f4003d3c3c7f0f1c00f4f03d
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c434tll c434tlr
noncomputable def c434trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc338f0ce3033bc0ce0c33bc00e0033b000ef0308000e3003b00ce
noncomputable def c434trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff333f0ccc3333ccccc0333c0cccc033000cf0033f00ccc333
noncomputable def c434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c434trl c434trr
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c434t⟩
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tll.values = true := by
  decide +kernel
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434trl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434trl.values = true := by
  decide +kernel
theorem c434trr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434trr.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c434trl c434trr (by decide +kernel) c434trl_closed c434trr_closed
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 788788647
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31f0c4f3cf0f033cfcf0f00fc03c000000c000c03cc0
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33833303080ce333bc3d3cf403d33c7cf130f7f3d
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 791988647
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331fcc4031f0f3f3cf0c7f003303c000000c003c03cc0
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33833303080ce333833d3cf4c3df3c403df0f7f3d
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 795188647
noncomputable def c437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3cc0f0f0f000000c00f003f00
noncomputable def c437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cf100f7f3130c7c313cc4cf1
noncomputable def c437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c437tll c437tlr
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcce00cc0ce3c3bf0e333bc0e0038c0e0c08f3dfcf4002030830e
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tll_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tll.values = true := by
  decide +kernel
theorem c437tlr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tlr.values = true := by
  decide +kernel
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c437tll c437tlr (by decide +kernel) c437tll_closed c437tlr_closed
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 804788647
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccccfef3f80c230f7c3d03f8cf100c7c3130f00003003c00f0f003d
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 807988647
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33333fbcfe0308c3df0f40fe33c4031f0c7c000000c00f0f003d
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 820788647
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f00fc03c03f000000c00f000cc0
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7c310cc7f313ff3ffcfcf3cfc0ff0031
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4f3dfcf4cfd30f7c3d3fc7ff100f433d
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330ff8ffefff8cfefff40c203fbcfe
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 823988647
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc403d33c4031f0c43f13ff0cfcf3f3c000000c00f0f3ffc
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83330ff8cfef3f8ffe0f0bffd03083fdf0f7cfd3ff40fe
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 827188647
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c4cf13fc7cfcfff3c000000c00f0f0031
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0ccfcfe0ff8ffe0f080fef3f7ffd0308cfe
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 3329588667
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303df00bcf1c3c4cf100f4031c0c4c3c0000c00f0f00f1
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3f3333ccfcc2c308cc20ccff33
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 8449588667
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f0308c02f00833333c7c3c00c403c0000c0030f003d
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 17409588667
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc02030833300c4cf10000c00f0f003d
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 772788687
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c400313c0c7f031300f3c03c000003000fc000f03c
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff0cecc0cff0330c33b30ce3c0f7f03d00308f0ce
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 779188687
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f1cc3c73031c00c43031fc0c4f03cfc0f0f000000003000fc0000031
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0308c0c20000b00020030b303d3c0f7003dfc3c4003d0c0f7f03d
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33bf0cef033830cecc33800cec0338c00e0003b000ef0038c0ce
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff333f0ccc3333ccccc0333c0ccfc033c00ccc033fc0ccc333
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
