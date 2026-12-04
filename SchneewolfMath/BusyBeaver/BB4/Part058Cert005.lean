import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c686M : Machine 4 := unpackMachine4 22574637207
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x7d845c251635400002c24000045c6ce158d52c00025874000000008501000000000080152c7000002000053400000800000009644501
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x94d681f623538d55a08207d4e356082081f400097d84537100025171b4ce538d50025a0450058c2591715538d50968207d
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474874933) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x58d50025912f00001c6ce240c000061170903000000096445c025381f623468d52c00001c08000500000d0a0001400968d1802535917236e
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x15645c6e3c94e38207d5632538c259155cc01630000955b2538c25a07d5c94e35a081f572538e08207d5c94e35a07d563
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40835092815) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2557687093389) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x208205a08025a08207d681f59171171b81f6000967d8442591000080000), (unpackWindows 8 3 6 0x2538c01631635402538d52c0009000140000), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474874933) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40835092815) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2557687093389) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 22638637207
noncomputable def c687tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa2645d34002800261d2cd60009875735800261d00000008a0400009892810000000040005380001009ace000040000045c9281
noncomputable def c687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae8ba699735800038a000a0132698002b22e9a65cd71745d34002800038a5cd62645d34002c5d174d2cd71745d34b35800038a
noncomputable def c687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770285573965) c687tll c687tlr
noncomputable def c687trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ae601322bc000322e4970000e8b925c059804c8af2cd6e8ba719735ba2e9c65cd60132718b35b22e9c65cd6c8ba718000004c497
noncomputable def c687trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b9c5d15bb016626456ee6b989915bb016717456ec05980025b39ae6c8ba2bc059ba2e8af9ae6e8ba2be6b980025b3
noncomputable def c687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24077592751) c687trl c687trr
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770275854790) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117444c8ba2e645c01300010000), (unpackWindows 6 3 5 0x26b980b35cd659ac0028000), c687t⟩
theorem c687tll_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tll.values = true := by
  decide +kernel
theorem c687tlr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tlr.values = true := by
  decide +kernel
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770285573965) c687tll c687tlr (by decide +kernel) c687tll_closed c687tlr_closed
theorem c687trl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687trl.values = true := by
  decide +kernel
theorem c687trr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687trr.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24077592751) c687trl c687trr (by decide +kernel) c687trl_closed c687trr_closed
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770275854790) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 22958637207
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc323cc8ccd3034f0d3f37fc000c7f000003c00f3000f1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc33f00ffc3ffcfff33f3ccffe3cf8cfef0cfff3
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 21813037227
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d30c8c3e03300310003c0000300f1
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 21813037287
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230f80310003c0003300f1
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 21813037327
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f8f3e30c8c0d3c34f3200c7cc003303000003c00fc000f1
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 21813037347
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f803f3034c3233c80310cc7c0c0003c0003300f1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 21813037427
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d30c8c3e03f00310003c0030f00f1
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 21813037447
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230f80310003c0003f00f1
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 21813037467
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230f80310003c0003f00f1
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 21813037527
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c000f000fc
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33c8ff230f8c0d00c433103c4c32
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 21813037547
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe00fcc3e3034c3233f803103c40fc0003c000ff03f1
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 21813037567
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc0003c000f00cfc
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00fcc3e33f83fe33c83f203c4c0d30c8ff2
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 21944237207
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3230f830303c4c0d0003c0000c40cd
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 22200237207
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cf83033cc80cd30c8c3e303403103c7f000003c00f300f0d
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 22264237207
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cf83033cc80cd30c8c3e303403103c7f000003c00f300f0d
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 22584237207
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cf13034f0df3000310003c00fc000f1
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcf833300ffc3e30c8f3230f8f3e
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 21819437227
noncomputable def c703tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ccf0333c00c0033300cc00033000c0000300003c000c00c
noncomputable def c703tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ccfcf33c3cc0cf3333cc00f3303cccc330f0ccfc330c3cc
noncomputable def c703tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c703tlll c703tllr
noncomputable def c703tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c7ffcc000c700310ff333fccc3f30cfccf3f30ffcc
noncomputable def c703tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0cbf0f10c037300d0c3c730f1c03c4c0f1f03c4f0f1
noncomputable def c703tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c703tlrl c703tlrr
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c703tll c703tlr
noncomputable def c703trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff2f3fcbf3f203fcb0ff20cfcb33f2c0fc8c3f2f0fc8f3f2
noncomputable def c703trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fef03fbf03e003fb00fe0c0fb303ecffc8fff2fffc8f03e
noncomputable def c703trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c703trll c703trlr
noncomputable def c703trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fefcffbc3fe0cffb33fe00ffb03fecc3f8f0fefc3f8c3fe
noncomputable def c703trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fffffe000ff003f0fffb3ffec3ff8cffef3ff8fffe
noncomputable def c703trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c703trrl c703trrr
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c703t⟩
theorem c703tlll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlll.values = true := by
  decide +kernel
theorem c703tllr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tllr.values = true := by
  decide +kernel
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c703tlll c703tllr (by decide +kernel) c703tlll_closed c703tllr_closed
theorem c703tlrl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlrl.values = true := by
  decide +kernel
theorem c703tlrr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlrr.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c703tlrl c703tlrr (by decide +kernel) c703tlrl_closed c703tlrr_closed
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trll.values = true := by
  decide +kernel
theorem c703trlr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trlr.values = true := by
  decide +kernel
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c703trll c703trlr (by decide +kernel) c703trll_closed c703trlr_closed
theorem c703trrl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trrl.values = true := by
  decide +kernel
theorem c703trrr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trrr.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c703trrl c703trrr (by decide +kernel) c703trrl_closed c703trrr_closed
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 21819437287
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fc8cf13fc4c0d3f300310003c0033300f1
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfffffe00ff03ff3f83fef0f80fe33f8ffe
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 21819437327
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc00c7cc00003c00fc0030c
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3e03f83f23c34c323cc8c3e
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 21819437367
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034ccc00c40f1f300c0c0003c00fc00f0c
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc33e3cf80fe0fc803e30c8f3203c8c3e
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 21819437387
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c7cc00003c00fc00ccc
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0fe00fcc3e30c8f320fc8f3e
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 21819437467
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c4c0d30c8ffc0003c0033f0031
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffefffbcfef0f80fe33f83fe
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 21819437487
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f13034f0df300cfc0003c00fc00031
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00ffc3f0cfcf3e3cc83f230f80fe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 21819437527
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc8c3e03f8cf203c4c0d30c83f2
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 21819437567
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe00fcc3e30c83f203f803103c4cfc0003c003ff0c0d
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 21819437587
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10fc4ffc0003c0033f0031
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe00fccfe0fc8c3e03f83fe
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 21822637207
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe00fc3f130340310003c0003c4c32
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 23045037227
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034c3100c7031f0c700c3033c0000030000033c0c
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f333bccec0ffcf2033b0f2f0c80f233cb0ce
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 23054637227
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d30c8c31f0c4c0d3033c0c0003000f000031
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f0338cce03c8cf2f3cbcce
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 23061037227
noncomputable def c716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc0fc000c0c3003000003000f003300
noncomputable def c716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4c31f0c7f0cf03030c3c30031
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c716tll c716tlr
noncomputable def c716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3230cbc323cc8f0dfcc4c0df037f0d
noncomputable def c716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccce33cbcf2033bcce
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c716t⟩
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tll.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tlr.values = true := by
  decide +kernel
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716trl.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716trr.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 23077037227
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c4c31f0c4c0c0003000f003c0c
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f803f30fc0fe30cbc3203c8cfe
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 23080237227
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c313034c0c0003000f000031
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfef0c80f203fbcfe
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 23083437227
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc313037c0d30300310003000f000c31
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f803f30fc0fe03c8c3ef0f8cfe
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 23086637227
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c313034c0c0003000f000031
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfef0c80f203fbcfe
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 23099437227
noncomputable def c721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c03330cc003300c0003000f000c0c
noncomputable def c721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034c31f0c4c0dff300310f333cc3f33031
noncomputable def c721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c721tll c721tlr
noncomputable def c721trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f23fcbff233cbcf2f0c80f2c3c83f2
noncomputable def c721trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3fcff8ffe33fbcfe0ffbffe
noncomputable def c721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c721trl c721trr
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c721t⟩
theorem c721tll_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tll.values = true := by
  decide +kernel
theorem c721tlr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tlr.values = true := by
  decide +kernel
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c721tll c721tlr (by decide +kernel) c721tll_closed c721tlr_closed
theorem c721trl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721trl.values = true := by
  decide +kernel
theorem c721trr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721trr.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c721trl c721trr (by decide +kernel) c721trl_closed c721trr_closed
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 23041837247
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc034c031f00c4300d3c033f00c00000f0000c0300031
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffc3c8003f300ff30f2cc0c800f20c3c8f0f2
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 23169837267
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc034c032f0037c03130034300d000c4f00cfc030f0000000330000c030c031
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ffc03ffc00f30033c00c003ffc3cb30f23c3c800f20c0cb30320c3c83003
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 23233837267
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f300c83032003c8003130034f0000000330000c030300d
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 23297837267
noncomputable def c725tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300313c033f00c000c4300c0000330003c003300c
noncomputable def c725tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c83032003c8c032f0034300dcc037c032
noncomputable def c725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c725tll c725tlr
noncomputable def c725trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000c0003c000cf0f2f03c830f2cc3cbf0f2
noncomputable def c725trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff003f300fff0030c00f30033c00c003f
noncomputable def c725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c725trl c725trr
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c725t⟩
theorem c725tll_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tll.values = true := by
  decide +kernel
theorem c725tlr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlr.values = true := by
  decide +kernel
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c725tll c725tlr (by decide +kernel) c725tll_closed c725tlr_closed
theorem c725trl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trl.values = true := by
  decide +kernel
theorem c725trr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trr.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c725trl c725trr (by decide +kernel) c725trl_closed c725trr_closed
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 23425837267
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x34300c000c4f000000003000cc000000c
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00030c00c30320c0340032300c800f2
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 23489837267
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c003f003c8c0320c0c8000330034003100034f0000000330000c030300d
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 23617837267
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f300c83032003c8003130034f0000000330000c030300d
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 23745837267
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f300c83032003c8003130034f0000000330000c030300d
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 23937837267
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0cc003f0c0cc3032003c8f0330c034003130034f0000000330000c030c032
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3300), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 23105837287
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc0340031300c7c0310c030f00c0000300003c003f00c
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fcc003f000c003fcc3c8f0f2cc0c800f20c3cbf0f2
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 23169837287
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c800f2c00c4300dcc034f00cfc030300c00000f000cc0300031
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03ff000c003fc00fcf0f2fc3c830f2303cbc0f2cc3c8c003
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 23233837287
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c80032c00c8300d00037000dcc03400313c033f00c0c03000000c000f000cc0330031
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03fc00fcc03ff000f00033000c003ffc3cb30f23c3cbc0f2c03c8c0f20c3c80003
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 23297837287
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03cb300dc00c4300d0c0c8f00cfc030300c00000f000cc0300031
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00fc003f3000fc003c00fff0f20000f30f2f03c830f23c3cb0003
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 23425837287
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c03f30c80f2000c0310037c000000c003030c0d
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 23553837287
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f2c00c0310003c003030c0d
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 23617837287
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc0300c4c0d0003c003030c32
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 23745837287
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0c0c800f2300cc003130034f0000000330000c030300d
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 23873837287
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8300dcc03430323c033f00c00000f0000c0300031
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ff00cc003f300fff0f20c3cb30f23c3c8c033
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 23937837287
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c3c8300dcc03430323c033f00c00000f0000c0300031
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fff033000fcc03ff00cf30333c3cbf0f2300ccf033
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 24065837287
noncomputable def c741tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc03cf0030c03c3003cc03cc00ff0000000f0003f00000c0
noncomputable def c741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf034003100cc4300d3f030f30c0c030f00c0f030ff0c
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65472) c741tll c741tlr
noncomputable def c741trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33330cc3cf2300cfc0330f0c800f20cc343f0d0c0c830f2
noncomputable def c741trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ffc3f3f3fcc003ff3ccfc0f330ccfc33333ccfccf3
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248883) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c741t⟩
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tll.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlr.values = true := by
  decide +kernel
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65472) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trl.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trr.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248883) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 24193837287
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f300cfc0333c3c800f20c3cbf0f20c037f00c000c4300c00000f0003c0303032
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 23041837327
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3203c8c0c0003c000030031
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 23105837347
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c800300c400d0003c003030c0d
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 23169837347
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c800300c400d0003c003030c0d
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 23233837347
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c8c3203c80310037c000000c003030c0d
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 23297837347
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c800300c400d0003c003030c0d
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 23425837347
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c800300c400d0003c003030c0d
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 23489837347
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c800300c400d0003c003030c0d
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 23553837347
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c8c3203c80310037c000000c003030c0d
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 23617837347
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c800300c400d0003c003030c0d
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 23745837347
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d30c80f230300310000c00f00000d
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 23873837347
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c803300c400d0003c003030c0d
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 23937837347
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f033000fc3033003c800333c0cc000d0c034300c00000f000000c43032
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 24065837347
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f03c8c0d30c8cf20cc7c0c00c40c00003c00303000d
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 24193837347
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c803300c400d0003c003030c0d
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 24257837347
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc03f03c803303cc00d3034c0c0003c0000c4c32
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 23045037367
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f200380310003c003030c0d
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 23048237367
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f200380310003c003030c0d
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 23061037367
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f200380310003c003030c0d
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 23064237367
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f200380310003c003030c0d
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 23080237367
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c0df0340310003c003030c31
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe03c803e03fbcfe
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 23083437367
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f200f80310003c003030c0d
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 23099437367
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f200f80310003c003030c0d
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 23041837387
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3203c80310003c003030c0d
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 23041837427
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3203c80310003c0030f0c0d
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 23045037447
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d30cbc31c0c4c313034c3cf0f003c0003c00c0f0031
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff33803fc0fc0cec338cf203cb0f2f3c8cce
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 23054637447
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c0df034c32f0f00310003c0030f3c31
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fccce33cbcf2033bcce
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 23061037447
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3034cf1f3c7c31fcf0031fcc433c30f3c3cfc00000f000300f300f3c
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcccefc380cef33bcf2fcc80f2f0c8f0dfc34c323ccbc0e
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 23070637447
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x355338201ee0009f040000a0d38201ef0c36aa4f77800282501ee2836aa407be30daa900000008a04003c1aabcc000f86aaf32ef48000100000000004000548000100000e0142ed00028002825
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7be3186d701ee2861b5c07bc3186d7000186aa67c0000050697000106aa67c07b80506bf000f0c35578f7ae318c36000e2835578f7a8a18c363dde0001228f7a8050c363deb0c630d8003e30d55e
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c6218c0a1800a18c361868a0dc35506a80010000), (unpackWindows 5 3 5 0xf73dde001c0028000), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 23077037447
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037c313037c3c0003c0030f0031
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfef0c80f203fbcfe
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 23080237447
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfe03c80fef3f8c323037c0d00c4000f000c3cf0c7c32
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 23083437447
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323037c0d30c80310003c0030f3c31
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe30fbc3e03fbcfe
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 23086637447
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfe03c80fef3f8c323037c0d00c4000f000c3cf0c7c32
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 23093037447
noncomputable def c775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcf0f0f3cfcf03c0ff03f000003c00f300c3c
noncomputable def c775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0dffc4c0df034331fcc40313ff3ffcf0c7cf1
noncomputable def c775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c775tll c775tlr
noncomputable def c775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff203c8cf2f3cbc323ccbfcdf334fcd30cbf32
noncomputable def c775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff3fbffefcf80fe33f803f
noncomputable def c775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c775trl c775trr
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tll_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tll.values = true := by
  decide +kernel
theorem c775tlr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tlr.values = true := by
  decide +kernel
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c775tll c775tlr (by decide +kernel) c775tll_closed c775tlr_closed
theorem c775trl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775trl.values = true := by
  decide +kernel
theorem c775trr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775trr.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c775trl c775trr (by decide +kernel) c775trl_closed c775trr_closed
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 23099437447
noncomputable def c776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf303fc00003c00fc00c3c
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0dfcc7cf1fff0031f0c7ff1
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3efcfbcf20fcbff23ccbf32ff34c32f0c80f2
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3f3ffbffe33fbcfe0ff803f
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tll.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 23045037467
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c0c4c0df034c3cf0f003c0003c00c0f0031
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcce00ff03f033b0cec3c8cf2f3c8cce
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 23054637467
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323037c0d30cbc3c0003c0030f0031
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fccce33cbcf2033bcce
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 23061037467
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034f0d00c4f3cfcf0c0df0f3cc030f03000003c00fc0033c
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcce0338cce00fc0f233c8f3230cbc32fccbcf2
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 23077037467
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfe03c80fef3f8c323037c0df0f0000f000c3c00c7c32
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 23080237467
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33f80f203fbcfe30c8c0df034c3c0003c0000c7c32
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 23083437467
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbc0d30c80310003c0030f0c0d
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe30fbc3e03fbcfe
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 23086637467
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33f80f203fbcfe30c8c0df034c3c0003c0000c7c32
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 23093037467
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d00c4ffcfff0331f3f3c3c33f03c00003c0030f03fc
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffffef3f8ffe00ffc3e03f8cf2f0c80f23fc8cfe
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 23099437467
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8c0df034c3233f0ffc0003c0030f0031
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffffe00fcc3ff3f83fef0f80fe33f8ffe
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 23169837487
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc037c0310c037f03c00000f0000c0f00031
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fff003000fff0f2cc0c800f23c3c8f003
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcfcc3f00), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 23233837487
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00c003ff00c83032003c80031f0034f0000000330000c0f0300d
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3f00), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 23297837487
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032003cb00310c037300dcc0f3f03c00000f0000c0f00031
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003ff00fcf003fc00c003f0000f0003f03c8f0f2fc3cbc003
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fcc00), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 23425837487
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f2f00c0310003c0030f0c0d
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 23489837487
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f2f00c0310003c0030f0c0d
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 23937837487
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00f23c0cff033000c4300d00000f0000c0f03032
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 24129837487
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34f3c00c4c0df303fc00003c00fc00c3c
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcc03f03cbc333f34c323ccbf33
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 23041837527
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0c3c0003c000f03c3c
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c8cf23fc8c0dfff00310cc4c32
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 23105837547
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7c3c3cf3f3c0303cc00003c00fc00c3c
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccf20c0c03f30c8f323c340cd33340f2
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 23233837547
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c830300c4c0d0003c0030f00cd
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 23297837547
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc3203c830300c4c0d0003c0030f00cd
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 23425837547
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c830330c8f0d0334f3200c4c3c3cf3f000003c00f300c0d
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 23489837547
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c830330c8f0d0334f3200c4c3c3cf3f000003c00f300c0d
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 23553837547
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34c3c3cf00313c03f000000c00f003cc0
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c80030c0cc323c340cd00c8f32
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 23617837547
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0030c0cf320334c3203c8c0d3cf0031f300000f003f0030f0f0d
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 23745837547
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f200cc3330334c32303430d3c34f32
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 23873837547
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33c833300fcf320334ccd30c80f2
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 24065837547
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7c3c3cf3f3c0303cc00003c00fc00c3c
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccf20ccc03f30c8f323c340cd33340f2
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 24193837547
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c833330c8f0d0334f3200c4c3c3cf3f000003c00f300c0d
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 24257837547
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30f0f3c00c7cc00003c00fc03fc0
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f30fcc0f20334c323cc8333
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 23045037567
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c80ce30f00310003c0000f0c0d
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 23054637567
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f203380310003c0030f0c0d
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 23061037567
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c80ce30c8c0d3c34f323cf3cc030f03000003c00fc00031
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 23077037567
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f203f80310003c0030f0c0d
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 23080237567
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f203f80310003c0030f0c0d
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 23083437567
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbc0d30c80310003c0030f0c0d
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe30fbc3e03fbcfe
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 23086637567
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f203f803f00c4c0d0003c0030f0c32
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 23093037567
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffc30f3c3c0003c000f00cfc
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00fc0fe33f83fe33c83f23034c3203c8ff2
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 23099437567
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe00fc3f230c80f203f8ffc00c4c3c0003c0033f0c0d
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 23041837587
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f230c80f200fcffc00c4c3c0003c0033f0c0d
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 24385837247
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc32030c0310003c000030c0d
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 24385837267
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f00c8c32000c0310037c000000c000030c0d
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 24385837367
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f00c8c32000c0310037c000000c000030c0d
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 24385837447
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc003f0c0fc00c30c0c8f03200f0c300d000c43031000f000003c003f000003f0f00d
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 24385837467
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc32030c0310003c0000f0c0d
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 24449837207
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c8003030c00d0003c0000c4c0d
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 24517037207
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e030cc0d0003c0000c4c32
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 24520237207
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e030cc0d0003c0000c4c32
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 24523437207
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f30c800e000c00d3037c000000c0000c4032
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 24526637207
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f30c800e000c00d3037c000000c0000c4032
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 24533037207
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e030cc0d0003c0000c4c32
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 24536237207
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e030cc0d0003c0000c4c32
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 24539437207
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f30c800e000c00d3037c000000c0000c4032
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 24542637207
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f30c800e000c00d3037c000000c0000c4032
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 24549037207
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f30c803e000c00d3037c000000c0000c4032
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 24552237207
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc003f0c0fc00c3000f800fe00f0c30320c034f00d000c400003c003f0000c0c4f032
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 24555437207
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030cc0d0003c0000c4c32
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 24558637207
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb00d303403200c70310000c00f00000d
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff0c3330c03fc00cc0300fb03e000c0c3
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 24705837207
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f3c34c323ccbcc000c43000003c00fc00c0d
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 24769837247
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0d0c037300d00cc7c031f30c7c3313f030f0c03c030fc0000000f0003cc000031
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc3ff00fc0c3f3c30f30f20030c003fcccc83c32cf0c830320cc37330dcc0c830f2
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 2) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 2) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 2) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 24769837267
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c003f0c3cbc0320c0c8f003f0034003100cc4f0000000330003c030300d
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 24769837447
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d6f06af134b5baf0bc4dadde000a0940004da6281000a000a094b5b80027c100000008a0405ab573bb4016b85ceed2ef48000100000000004000548000100016a0142ed000041a6281
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16ad5e177c05ae1785df000abc2e75cb5b80506bf000b06ae75c05a8a0d5df0000d5cda5c0002e6d30300000141a5c002ae6da9aadde00012280028a0da9a00002834c0c0006173697
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x185e1abc61736ae601417368a0d5e1706ac0010000), (unpackWindows 5 3 5 0x16b7016b5bbc0028000), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 24833837207
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3303cc000c4f000000c00f003f00
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc8003030cc320c34f0d00c8332
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 25025837247
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc034c031f00c4300d3c033f00c00000f0000c0300031
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffc3cc003f300ff30f3cc0c800f30c3ccf0f3
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 25025837267
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc003f300c830320c0cc003130034f0000000330000c030300d
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 25025837447
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1eadb5acb407adad6b2d01ea2836cb400280028253d5e000a09407ac1b6b2d000f6b2eb30003c1abacc000edb2eb32af48000100000000004000548000100000e0142ad00000002281
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xedb5975c003dad65d7000e283575c0005acb99f01ea0141afc003c1b65d7000106ae67c000597338300000141a5c0000a0d383000a0001228f57800048a0000d5cce0c00036cb99f
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883353537) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b36d6836c0140506dacb6d9706ac0010000), (unpackWindows 5 3 5 0xf53d5e001c0028000), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883353537) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 25160237207
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b300d0c0cb3032300c7c03100000f000000c4300d
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffc3cc003f300ff30f3fc03800f30c3ccf0f3
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 25163437207
noncomputable def c843tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323037c0d00cb0310037c000000c0000c700d
noncomputable def c843tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce3f38ccef3383cef0380ce003b00e303b0ce
noncomputable def c843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c843tll c843tlr
noncomputable def c843trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcc0f3c3ccc3300cf033f0cccf3
noncomputable def c843trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffc0fcc3ff0fccff
noncomputable def c843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c843trl c843trr
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c843t⟩
theorem c843tll_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tll.values = true := by
  decide +kernel
theorem c843tlr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tlr.values = true := by
  decide +kernel
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c843tll c843tlr (by decide +kernel) c843tll_closed c843tlr_closed
theorem c843trl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843trl.values = true := by
  decide +kernel
theorem c843trr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843trr.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c843trl c843trr (by decide +kernel) c843trl_closed c843trr_closed
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 25166637207
noncomputable def c844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bc0d30cb0310003c0000c4c0d
noncomputable def c844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3cffce333bcce3f3b033
noncomputable def c844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c844tll c844tlr
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3fffcc3f3cfccff300fc0ff
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c844t⟩
theorem c844tll_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tll.values = true := by
  decide +kernel
theorem c844tlr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tlr.values = true := by
  decide +kernel
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c844tll c844tlr (by decide +kernel) c844tll_closed c844tlr_closed
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 25176237207
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e00cc0f30034c0d0003c0000c4c32
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 25179437207
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc0e30c800e00cc00d3037c000000c0000c4032
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 25189037207
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03ccc0d0003c0000c4c32
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 25192237207
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3dda0001228003804ebae01ef4a5291407bb974a4501eeba52914002800048a01ee0009ae400280027253dda0009c96ed4800010000000000400054800010000000008a0407b89cba45
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xeba5237c003d2948df000e272e37c000529199f01ee01396dc003b9748df0000e5c667c00052333830000013965c00009cb383000eba46f38003d291bce0000b8cce0c0002e9199f
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 999758798) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x294a2e9472e94a45748b971009c272c0010000), (unpackWindows 5 3 5 0xf73dda001c0028000), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 999758798) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 25195437207
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f8ffe30fbc3e33fbc0d30c80310003c003037c32
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 25198637207
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0cfc3230f8cfe3037c0d0003c0000c4c32
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
