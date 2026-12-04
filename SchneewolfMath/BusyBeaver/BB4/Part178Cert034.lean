import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2963M : Machine 4 := unpackMachine4 25391845377
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc333cf8c3e0cf8cfe0fc4fcc03c4ccc00c03f00f30332
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcff3ffcfcf303cccf30fcfc3f
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 2348805397
noncomputable def c2964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1c3c0ccc00c303003c3ccc
noncomputable def c2964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f33fbcfeffc4c3ef0fbc33
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2964t⟩
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tl.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tr.values = true := by
  decide +kernel
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 3628805397
noncomputable def c2965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cc30f03c40303330c3e
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2965t⟩
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  decide +kernel
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 4908965397
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc7c3f13cfc403f1c03c7c0f1c0fc730cc0003030ccc03c00030c00c000f0f03c000f1
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30f00c3f030f3c03f00333c0cff00ffc3f830fecc3f8303e0030b00c2cc0f80033
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 4909445397
noncomputable def c2967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c008ff10fc73f1ffc7ccc03c70f000c00f033330f1
noncomputable def c2967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff03c30fcc3c033f0cccfec308c3ef3f800f
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2967t⟩
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tl.values = true := by
  decide +kernel
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tr.values = true := by
  decide +kernel
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 4909765397
noncomputable def c2968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc30ffcccf3ef0cfcf30f080f10308ccc00c03303f30c3e
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2968t⟩
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  decide +kernel
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 4910085397
noncomputable def c2969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccc3e3cfbf3303080020c08fcc00c0ccc03c43c2
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2969t⟩
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  decide +kernel
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 4910245397
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330bc0020030bc0c20f33000f1000c00cf00c33003f1
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f3ccccf00f00c3cf0330c0f830fe0f3f80333
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249026) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249026) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 4910885397
noncomputable def c2971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30fbc3303c403033300f2
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2971t⟩
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  decide +kernel
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 4911045397
noncomputable def c2972tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7369785e0d28da5e17834001d785e0d1cda2617834a368985e0d0aba5e17834001c985e0d0002800992c000b785e4b1cda000981c000000006000005e17180a3680026070aba2617834
noncomputable def c2972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28da26176c22ae9785db08aba26176c273680025b0a8da00096c27368985db08002a61758e000b785d63a8da000038200010b8ca05cda0000382000a0001638aba00096c2
noncomputable def c2972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2972tll c2972tlr
noncomputable def c2972trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x42f0bbb039a04c2f4d7468000a2700010bc9c5c0e68000a276d1a000289db4380004830156000120c00726176caa369785db0800700096ca001d785db280000132717
noncomputable def c2972trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1746c2f0a5f6d1b0bc297c055c2f0a5f5d1a04c297db468130a5f039b0bc297db46c2f0bd3015604c297c0e6c2f0bd36d1a04c2f4c055c2f0bd35d1b0bc2f4c0e68130a5f
noncomputable def c2972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599473912787) c2972trl c2972trr
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982762940098) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f0ba61785e004c00048000), (unpackWindows 10 3 5 0x28da39b42ae80039b46ae8d039a02ac0028000), c2972t⟩
theorem c2972tll_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tll.values = true := by
  decide +kernel
theorem c2972tlr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tlr.values = true := by
  decide +kernel
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2972tll c2972tlr (by decide +kernel) c2972tll_closed c2972tlr_closed
theorem c2972trl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972trl.values = true := by
  decide +kernel
theorem c2972trr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972trr.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599473912787) c2972trl c2972trr (by decide +kernel) c2972trl_closed c2972trr_closed
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982762940098) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 4911365397
noncomputable def c2973tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa981dad95400012caeee0a9800079542a6003b6550002b659924000000006000028007924000a796649000000ebbb8
noncomputable def c2973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1cd96572800700075ca001c7965728002800048e0000000ca040001d77281000195dca04a980000a9e
noncomputable def c2973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728053242196) c2973tll c2973tlr
noncomputable def c2973trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54800782f4c2a0000e0c00000f271700012cc9c5ca9835b2ae6000b2cad378a9800f2ae62a6076cab980548000383
noncomputable def c2973trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c2ad6b5b2d30a80ed6cb4c2a76b5b2c054b5b2cc30152d9660bc05480f2cc3015276cb30d30a80076cb
noncomputable def c2973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22714619951) c2973trl c2973trr
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672052446) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6cb27965ad91db201e4d6b4ed680ed965603ac0038000), (unpackWindows 4 3 5 0x2a6002a40028000), c2973t⟩
theorem c2973tll_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tll.values = true := by
  decide +kernel
theorem c2973tlr_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tlr.values = true := by
  decide +kernel
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728053242196) c2973tll c2973tlr (by decide +kernel) c2973tll_closed c2973tlr_closed
theorem c2973trl_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973trl.values = true := by
  decide +kernel
theorem c2973trr_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973trr.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22714619951) c2973trl c2973trr (by decide +kernel) c2973trl_closed c2973trr_closed
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672052446) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 4911525397
noncomputable def c2974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83f13fc7ff103c4cf100c0cccf333cf1
noncomputable def c2974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f33fbcfec3c8c3ef0fbc33
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2974t⟩
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tl.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tr.values = true := by
  decide +kernel
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 4911685397
noncomputable def c2975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3ef0cc0f200c0ccc03c43f2
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2975t⟩
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  decide +kernel
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 4911845397
noncomputable def c2976tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x291a25b79442ae976de510aba00f7944a46803de510aba25b7944000a00264b0002de5792c0000000060000025b7180000176dc60291a0009944
noncomputable def c2976tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ddb758ea468000227a91a0000382000a0001638002a5b758ea469795e51000000032812ae8995e51291a26579442ae9795e51000036e3281
noncomputable def c2976tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824576137540) c2976tlll c2976tllr
noncomputable def c2976tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaba5e578b6a469795e2da91a5db78b62ae8995e2da91a26578b62ae896de2da91a25b78b6a46800262d8aba00f78b6a46803de2d8aba5db78b6
noncomputable def c2976tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23488000483000004c9c5c0075e576caa469795db280558000483a46976ddb2800726576caa4680025b2a91a00f76caa46896ddb2a91a26576ca
noncomputable def c2976tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879086794) c2976tlrl c2976tlrr
noncomputable def c2976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737123801270) c2976tll c2976tlr
noncomputable def c2976trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23489eedbd35d22dbb6f4d748812dbd38d2204b6f4d7489eedbd300012bb6eed7488007bd35d22000289e3488000a27000004b6eee3488007bd3
noncomputable def c2976trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2348b6f2bd301572bcaf4e3489ef2bd30156dbcaf4d748b6f2bd38d2204caf4c0559ef2bd35d232bb6f4e348caedbd35d2204caf4d7489ef2bd3
noncomputable def c2976trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2424700853203) c2976trll c2976trlr
noncomputable def c2976trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55b6eda5f5d22dbb697c0559eeda5f5d227bb697e3489eeda5f015604b697d748812da5f8d232bcaf4d7488007a5f8d22001e97e348812da5f
noncomputable def c2976trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1748caf2a5f8d232bca97e3489ef2a5f5d22dbca97e348b6f2a5f5d2204ca97e3488132a5f01572bb697d748caeda5f8d232bb697d7489ef2a5f
noncomputable def c2976trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2424700852831) c2976trrl c2976trrr
noncomputable def c2976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1600088124371) c2976trl c2976trr
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78587671) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xbcae995eedba5b701ef2bc9b791ef202652bb5b769eed025a00240038000), (unpackWindows 7 3 5 0x148d0aba46915d2202ac0028000), c2976t⟩
theorem c2976tlll_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tlll.values = true := by
  decide +kernel
theorem c2976tllr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tllr.values = true := by
  decide +kernel
theorem c2976tll_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824576137540) c2976tlll c2976tllr (by decide +kernel) c2976tlll_closed c2976tllr_closed
theorem c2976tlrl_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tlrl.values = true := by
  decide +kernel
theorem c2976tlrr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tlrr.values = true := by
  decide +kernel
theorem c2976tlr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879086794) c2976tlrl c2976tlrr (by decide +kernel) c2976tlrl_closed c2976tlrr_closed
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737123801270) c2976tll c2976tlr (by decide +kernel) c2976tll_closed c2976tlr_closed
theorem c2976trll_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976trll.values = true := by
  decide +kernel
theorem c2976trlr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976trlr.values = true := by
  decide +kernel
theorem c2976trl_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2424700853203) c2976trll c2976trlr (by decide +kernel) c2976trll_closed c2976trlr_closed
theorem c2976trrl_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976trrl.values = true := by
  decide +kernel
theorem c2976trrr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976trrr.values = true := by
  decide +kernel
theorem c2976trr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2424700852831) c2976trrl c2976trrr (by decide +kernel) c2976trrl_closed c2976trrr_closed
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1600088124371) c2976trl c2976trr (by decide +kernel) c2976trl_closed c2976trr_closed
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78587671) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 6188949397
noncomputable def c2977tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f03c3c3f0f000fc0c0f0000c000f0c03c3c0f0
noncomputable def c2977tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc403f1c0fc400f1f0fc030cccc33300f1
noncomputable def c2977tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c2977tlll c2977tllr
noncomputable def c2977tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1c3fc4cff1f3fc7f3f10cfc733f13cfc40ff1
noncomputable def c2977tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fbf3fd0c0fb33fd3ffc7fff10cff4f3fd
noncomputable def c2977tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c2977tlrl c2977tlrr
noncomputable def c2977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c2977tll c2977tlr
noncomputable def c2977trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffefcff80ffec3ffb33fe3c3fbf0fe0cff8f3fe
noncomputable def c2977trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cf0033f00cffffe0fffb3ffe3fff80033
noncomputable def c2977trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249854) c2977trll c2977trlr
noncomputable def c2977trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3c030fc0c3cf00fc03cf000ff003ff00f
noncomputable def c2977trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3ff0cf3033fc0cf3c33c33cf
noncomputable def c2977trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246543) c2977trrl c2977trrr
noncomputable def c2977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c2977trl c2977trr
noncomputable def c2977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c2977tl c2977tr
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2977t⟩
theorem c2977tlll_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tlll.values = true := by
  decide +kernel
theorem c2977tllr_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tllr.values = true := by
  decide +kernel
theorem c2977tll_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c2977tlll c2977tllr (by decide +kernel) c2977tlll_closed c2977tllr_closed
theorem c2977tlrl_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tlrl.values = true := by
  decide +kernel
theorem c2977tlrr_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tlrr.values = true := by
  decide +kernel
theorem c2977tlr_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c2977tlrl c2977tlrr (by decide +kernel) c2977tlrl_closed c2977tlrr_closed
theorem c2977tl_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c2977tll c2977tlr (by decide +kernel) c2977tll_closed c2977tlr_closed
theorem c2977trll_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977trll.values = true := by
  decide +kernel
theorem c2977trlr_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977trlr.values = true := by
  decide +kernel
theorem c2977trl_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249854) c2977trll c2977trlr (by decide +kernel) c2977trll_closed c2977trlr_closed
theorem c2977trrl_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977trrl.values = true := by
  decide +kernel
theorem c2977trrr_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977trrr.values = true := by
  decide +kernel
theorem c2977trr_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246543) c2977trrl c2977trrr (by decide +kernel) c2977trrl_closed c2977trrr_closed
theorem c2977tr_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c2977trl c2977trr (by decide +kernel) c2977trl_closed c2977trr_closed
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c2977tl c2977tr (by decide +kernel) c2977tl_closed c2977tr_closed
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 8748805397
noncomputable def c2978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf303c4c3e00c0ccc3f30f3e
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2978t⟩
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  decide +kernel
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 10029125397
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c4fc31ff0c400f1030c43c31000c030cccc3333c31
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30f3c0cc030f30c3c303e0cc08f302fcc0b303e
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 10030245397
noncomputable def c2980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fffcc00ffcccf3ef0cfcf33c080f13008fcc00c0ccc00c4c3e
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2980t⟩
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  decide +kernel
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 10031045397
noncomputable def c2981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc30ffcccf3ef0cfcf33cc80f130c8fcc00c0ccc00c4c3e
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2981t⟩
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  decide +kernel
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 10031845397
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c4c323cc803100c0ccc3f30331
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcc30f033ff3330f8f3ef0cfcf3
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 11308965397
noncomputable def c2983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30c3ff333cfbc33f3cc0f10008ccc00c03303f30c3e
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2983t⟩
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  decide +kernel
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 11309285397
noncomputable def c2984tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x23f300f10fc4ccc00c00f003303cc
noncomputable def c2984tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe3cf80fe33f8c3e03083c200f833e
noncomputable def c2984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2984tll c2984tlr
noncomputable def c2984trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf3330cfc330ccff33
noncomputable def c2984trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2984trl c2984trr
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2984t⟩
theorem c2984tll_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tll.values = true := by
  decide +kernel
theorem c2984tlr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tlr.values = true := by
  decide +kernel
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2984tll c2984tlr (by decide +kernel) c2984tll_closed c2984tlr_closed
theorem c2984trl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984trl.values = true := by
  decide +kernel
theorem c2984trr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984trr.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2984trl c2984trr (by decide +kernel) c2984trl_closed c2984trr_closed
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 11309445397
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff800230f8f3e3f300f100c00f033303f1
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c30ffc3fccff3cfff3f0cc333fccfc0f
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 11309765397
noncomputable def c2986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3cc00230f8fcc00c0ccc03c4f3e
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2986t⟩
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  decide +kernel
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 11310085397
noncomputable def c2987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3cc00230f8fcc00c0ccc03c4f3e
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2987t⟩
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  decide +kernel
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 11310245397
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f800230f8f3e3f300f100c00f033303f1
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c30ffc3fccff3cfff300cfc33fccfc0f
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 11310885397
noncomputable def c2989tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c4ccc00c00f00333ccc
noncomputable def c2989tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3effc803e30fbf3230cbc323ccbcf2
noncomputable def c2989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2989tll c2989tlr
noncomputable def c2989trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cfc330cccffefcf8cfef3fbffe
noncomputable def c2989trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30ff3cfff3f03cf0f
noncomputable def c2989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2989trl c2989trr
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2989t⟩
theorem c2989tll_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tll.values = true := by
  decide +kernel
theorem c2989tlr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tlr.values = true := by
  decide +kernel
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2989tll c2989tlr (by decide +kernel) c2989tll_closed c2989tlr_closed
theorem c2989trl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989trl.values = true := by
  decide +kernel
theorem c2989trr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989trr.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2989trl c2989trr (by decide +kernel) c2989trl_closed c2989trr_closed
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 11311045397
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe00c8c3e3cf8fcc03c40cc00c00f033303f1
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f0c3ff0ffccfcf3f0cc3333ccfff3
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 11311365397
noncomputable def c2991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f803230f8f3e3f300f100c00f033303f1
noncomputable def c2991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0c3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2991t⟩
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tl.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tr.values = true := by
  decide +kernel
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 11311525397
noncomputable def c2992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3cc03230f8fcc00c0ccc03c4f3e
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2992t⟩
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992t.values = true := by
  decide +kernel
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 11311685397
noncomputable def c2993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc30ffcccf3ef0cfcf30fc803203c8fcc00c0ccc03c4c3e
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2993t⟩
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  decide +kernel
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 11311845397
noncomputable def c2994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f803230f8f3e3f300f100c03f033303f1
noncomputable def c2994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c30ffc3fccff3cfff3f0cff3303cfc0f
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2994t⟩
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tl.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tr.values = true := by
  decide +kernel
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 12588805397
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00ccc3e3cf8cfe3f300f100c00f033303f1
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f003cc0ffccfcf3ffcfc0f
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 16428805397
noncomputable def c2996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fbc330cfccf1f3c7ccc00c0ccc03c4c3e
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2996t⟩
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  decide +kernel
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 17708965397
noncomputable def c2997tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333ccccc300ccc3330f0cfc333000c303003c300c
noncomputable def c2997tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023308ff1ffc7c0233c7cf13f33fcc03c43f1
noncomputable def c2997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2997tll c2997tlr
noncomputable def c2997trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe30cccfef3f8ffef0f8f3e3f0bfc230fbf3e
noncomputable def c2997trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3ff3cfff30cccf33fccfc3f
noncomputable def c2997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2997trl c2997trr
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2997t⟩
theorem c2997tll_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tll.values = true := by
  decide +kernel
theorem c2997tlr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tlr.values = true := by
  decide +kernel
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2997tll c2997tlr (by decide +kernel) c2997tll_closed c2997tlr_closed
theorem c2997trl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997trl.values = true := by
  decide +kernel
theorem c2997trr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997trr.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2997trl c2997trr (by decide +kernel) c2997trl_closed c2997trr_closed
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 17709285397
noncomputable def c2998tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e54d6b65700f535ad95c2d54d6b6570b551dad95c4e5403b65700f51dad95c4e5476b65700f500ed95c000ad9475500f5000795c000079474f0000000018000011d1c60000280079240000d9474f0b5500ed95c
noncomputable def c2998tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7800754a2d54d6caf1939535b2bc64e5476caf180f51db2bc62d5476caf180f535b2bc62d5403caf180f50000b9e03d403caf18002800048e0000000ca0400068e3281000b1d1d23939500f2bc6
noncomputable def c2998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22739754340) c2998tll c2998tlr
noncomputable def c2998trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a9db28ab001e03ca2ac0079db28ab015328eb27c00000f2797000128e9e5c002ca3aaa77aae0000e0ca9cb65156a01520000e0c007b65156a016a79455a8a9c9e5156a016ad9455a80004a3a383
noncomputable def c2998trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32abb5ad6cb7aaed6b5b2eaabb5ad6cbaaae76b5b2f2ab80ed6cb7aae76b5b2f2ab9dad6cb7aae03b5b2eaab80076cbcaae001db2ca9cb5b28ab001ed6ca2ac05ab5b28ab7aae001db2eaab80ed6cb
noncomputable def c2998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729236056235) c2998trl c2998trr
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2045056362) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9474d6c8ed900f26ca27945ad69dad01db1d1c0038000), (unpackWindows 9 3 5 0x1539016a003d39516aa03d402a40028000), c2998t⟩
theorem c2998tll_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tll.values = true := by
  decide +kernel
theorem c2998tlr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tlr.values = true := by
  decide +kernel
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22739754340) c2998tll c2998tlr (by decide +kernel) c2998tll_closed c2998tlr_closed
theorem c2998trl_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998trl.values = true := by
  decide +kernel
theorem c2998trr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998trr.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729236056235) c2998trl c2998trr (by decide +kernel) c2998trl_closed c2998trr_closed
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2045056362) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 17709765397
noncomputable def c2999tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330f0cfc30ccc3033c0c00c00f0003030c
noncomputable def c2999tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bf02330bcc2300bc02ff300f10fc4f02
noncomputable def c2999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2999tll c2999tlr
noncomputable def c2999trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8033fcf8cfe30fbc3e3cfbcfe
noncomputable def c2999trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcff30ffc3ff3cfff300fc33f
noncomputable def c2999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2999trl c2999trr
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2999t⟩
theorem c2999tll_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tll.values = true := by
  decide +kernel
theorem c2999tlr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tlr.values = true := by
  decide +kernel
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2999tll c2999tlr (by decide +kernel) c2999tll_closed c2999tlr_closed
theorem c2999trl_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999trl.values = true := by
  decide +kernel
theorem c2999trr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999trr.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2999trl c2999trr (by decide +kernel) c2999trl_closed c2999trr_closed
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 17710085397
noncomputable def c3000tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c7ccc00c00f033303cc
noncomputable def c3000tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f8fc2fc08cc2f30bfc2
noncomputable def c3000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c3000tll c3000tlr
noncomputable def c3000trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0cc333fcccffefcf8cfef3fbffe
noncomputable def c3000trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f3fcfff3f0fcf3f
noncomputable def c3000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3000trl c3000trr
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3000t⟩
theorem c3000tll_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tll.values = true := by
  decide +kernel
theorem c3000tlr_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tlr.values = true := by
  decide +kernel
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c3000tll c3000tlr (by decide +kernel) c3000tll_closed c3000tlr_closed
theorem c3000trl_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000trl.values = true := by
  decide +kernel
theorem c3000trr_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000trr.values = true := by
  decide +kernel
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3000trl c3000trr (by decide +kernel) c3000trl_closed c3000trr_closed
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 17710245397
noncomputable def c3001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f30fbc3303c40303330cc2
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3001t⟩
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  decide +kernel
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 17710885397
noncomputable def c3002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fbc330cfccf2f3cbccc00c0ccc03c4c3e
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3002t⟩
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  decide +kernel
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 17711045397
noncomputable def c3003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f30fbc330cffc3233cbccc00c0ccc03c7cf2
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3003t⟩
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003t.values = true := by
  decide +kernel
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 17711365397
noncomputable def c3004tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff33ccc00c00f033303cc
noncomputable def c3004tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbcf2f0cbf3233c8ff2
noncomputable def c3004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3004tll c3004tlr
noncomputable def c3004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33fffcfc3f3cfff33f0cc3333ffbf3e33fbcfefffbcf3
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3004t⟩
theorem c3004tll_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tll.values = true := by
  decide +kernel
theorem c3004tlr_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tlr.values = true := by
  decide +kernel
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3004tll c3004tlr (by decide +kernel) c3004tll_closed c3004tlr_closed
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tr.values = true := by
  decide +kernel
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 17711685397
noncomputable def c3005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcf230f80f100c0cccf330cf2
noncomputable def c3005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33f3ffbffef0ccf3f
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3005t⟩
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005tl.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005tr.values = true := by
  decide +kernel
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 17711845397
noncomputable def c3006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbcf230fbc3e03c7c3200c0cccf330cf2
noncomputable def c3006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3ff0cfc3f0cfccff
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3006t⟩
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tl.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tr.values = true := by
  decide +kernel
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 18988805397
noncomputable def c3007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff8c3e03c43f13cf83cc3f30ccc00c00f0f333fcc
noncomputable def c3007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcfcff3ffcccf30ccff33f3cfc3f
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3007t⟩
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tl.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tr.values = true := by
  decide +kernel
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 21548805397
noncomputable def c3008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc4c3e3cf8fcc00c00f033300f1
noncomputable def c3008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3008t⟩
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008tl.values = true := by
  decide +kernel
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008tr.values = true := by
  decide +kernel
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 22828805397
noncomputable def c3009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30cffc33fccfcf303c4c3e00c0ccc3f30f3e
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3009t⟩
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  decide +kernel
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 24108965397
noncomputable def c3010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf80f10fc40c20c30ccc00c00f00030fcc
noncomputable def c3010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3ffccfcf33ff8033f0cfff3
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3010t⟩
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tl.values = true := by
  decide +kernel
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tr.values = true := by
  decide +kernel
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 24109285397
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf8cfe30f80c200f833e03c43cc3f300cc00c00f033303f1
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0cffff3f0fff3ff3cff3333cc33330cfc333cccff3
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 24109445397
noncomputable def c3012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cffcf3f0cff33ffcc0c230f8fcc00c0ccc03c4f3e
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3012t⟩
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012t.values = true := by
  decide +kernel
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 24109765397
noncomputable def c3013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30cfff333cfbc33f3cc0f10308ccc00c03303f30c3e
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3013t⟩
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  decide +kernel
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 24110085397
noncomputable def c3014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffcccf3ef0cfcf303080020c08fcc00c0ccc03c4c3e
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3014t⟩
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014t.values = true := by
  decide +kernel
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 24110245397
noncomputable def c3015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80c230f8f3e3f300f100c00f033303f1
noncomputable def c3015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff3f0cc333fccfc3f
noncomputable def c3015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3015tl c3015tr
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3015t⟩
theorem c3015tl_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tl.values = true := by
  decide +kernel
theorem c3015tr_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tr.values = true := by
  decide +kernel
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3015tl c3015tr (by decide +kernel) c3015tl_closed c3015tr_closed
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 24110565397
noncomputable def c3016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffcc03ffcccf3ef0cfcf303c8fcc03c4f0c00c0c0c3330c3e
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3016t⟩
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  decide +kernel
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 24110885397
noncomputable def c3017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc33ff0cff33f3cc0f230f8fcc00c0ccc03c4f3e
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3017t⟩
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  decide +kernel
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 24111045397
noncomputable def c3018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33ff3cfc33fccfff33cf80f230f8fcc00c0ccc03c40fe
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3018t⟩
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  decide +kernel
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 24111365397
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80f230f8f3e3f300f100c03f033303f1
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 24111525397
noncomputable def c3020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c8c3e3cf80f100c0ccc3f303f1
noncomputable def c3020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3020t⟩
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tl.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tr.values = true := by
  decide +kernel
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 24111685397
noncomputable def c3021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30cfff333cfbc33f3cc0f20fc8fcc00c0ccc03c4c3e
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3021t⟩
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  decide +kernel
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 24111845397
noncomputable def c3022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80f230f8f3e3f300f100c03f033303f1
noncomputable def c3022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff0fcfff3f0cff33f3cfc3f
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3022t⟩
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022tl.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022tr.values = true := by
  decide +kernel
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 25388805397
noncomputable def c3023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cff333cf8cfe3ff80f10fc4ccc00c03f03f30c3e
noncomputable def c3023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0fc33ff3cc3f3ffcff3f
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3023t⟩
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tl.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tr.values = true := by
  decide +kernel
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 1069461437
noncomputable def c3024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700d00c40f1c3c7c3c33f0cf000c3c30f3c3cfc
noncomputable def c3024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f0cffcd3008c3e0f373cdc334ccdf334fcd
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3024t⟩
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tl.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tr.values = true := by
  decide +kernel
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 1068853437
noncomputable def c3025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc3cd3f34ccdfff00f1f337fcd
noncomputable def c3025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3025tl c3025tr
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3025t⟩
theorem c3025tl_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tl.values = true := by
  decide +kernel
theorem c3025tr_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tr.values = true := by
  decide +kernel
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3025tl c3025tr (by decide +kernel) c3025tl_closed c3025tr_closed
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 1069021437
noncomputable def c3026tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3030cc3f33033cc0cc30000c0c030fc0c3fc30
noncomputable def c3026tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c3f0f3fc3c3ccf0f03cff3c3f3f0fffc3f03c
noncomputable def c3026tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c3026tlll c3026tllr
noncomputable def c3026tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fc3f3f3fcfc3cff3f0fcffcf030fc3c3f03cfc
noncomputable def c3026tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c034000d0c03430f1ffff00031003c43cf1
noncomputable def c3026tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c3026tlrl c3026tlrr
noncomputable def c3026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c3026tll c3026tlr
noncomputable def c3026trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0d3cc37f30d0fc37fc0d030343c0d3f034330d
noncomputable def c3026trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002fcf34ffcdfff37fccd3c337f0cd3f334f3cd
noncomputable def c3026trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c3026trll c3026trlr
noncomputable def c3026trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc333fcf8f033fc0ccfc3e0c0f8f03e0f0f8f33e
noncomputable def c3026trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcffcf3fcfcfff333cccff3333fccff0f3
noncomputable def c3026trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c3026trrl c3026trrr
noncomputable def c3026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c3026trl c3026trr
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c3026t⟩
theorem c3026tlll_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tlll.values = true := by
  decide +kernel
theorem c3026tllr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tllr.values = true := by
  decide +kernel
theorem c3026tll_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c3026tlll c3026tllr (by decide +kernel) c3026tlll_closed c3026tllr_closed
theorem c3026tlrl_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tlrl.values = true := by
  decide +kernel
theorem c3026tlrr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tlrr.values = true := by
  decide +kernel
theorem c3026tlr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c3026tlrl c3026tlrr (by decide +kernel) c3026tlrl_closed c3026tlrr_closed
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c3026tll c3026tlr (by decide +kernel) c3026tll_closed c3026tlr_closed
theorem c3026trll_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trll.values = true := by
  decide +kernel
theorem c3026trlr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trlr.values = true := by
  decide +kernel
theorem c3026trl_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c3026trll c3026trlr (by decide +kernel) c3026trll_closed c3026trlr_closed
theorem c3026trrl_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trrl.values = true := by
  decide +kernel
theorem c3026trrr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trrr.values = true := by
  decide +kernel
theorem c3026trr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c3026trrl c3026trrr (by decide +kernel) c3026trrl_closed c3026trrr_closed
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c3026trl c3026trr (by decide +kernel) c3026trl_closed c3026trr_closed
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 1069181437
noncomputable def c3027tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x293a000050d0000373a05677a00002810000000ca0400039d0281000a00272d0c53000028100000000600b9d8000180017200036928530000281
noncomputable def c3027tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15a000120e93b8000a2a2d26000e8e80028dcea42298a0000c0af4280003022d26002af44002806e7650172000ddb4002800068e
noncomputable def c3027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24159644089) c3027tl c3027tr
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b9c01b80018000), (unpackWindows 11 3 5 0x2e693bcef401685a4e85318a6bd0a53140028000), c3027t⟩
theorem c3027tl_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tl.values = true := by
  decide +kernel
theorem c3027tr_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tr.values = true := by
  decide +kernel
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24159644089) c3027tl c3027tr (by decide +kernel) c3027tl_closed c3027tr_closed
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 1069341437
noncomputable def c3028tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x739c001e69000280079a42b9c001e6900598000a9c00000000600b3a800018074ea0000601ce98000a9c
noncomputable def c3028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x745c352a2e5ce70d4a8b98b9c352a2e40570d4a8b90000000ca04000294c28100003529854ae70d4a8b9
noncomputable def c3028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2398470830500) c3028tll c3028tlr
noncomputable def c3028trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b9c0001238002800048e739c000123805980035552b9c01a9535ce7006a54d8b9c01a9535ce98003555
noncomputable def c3028trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x73920000e0c0028d4a73201520000e0dce8806a72a745c000dca8057006a72a2ba201a9caa2e8806a72a
noncomputable def c3028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749203371818) c3028trl c3028trr
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671524173) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a9401a80018000), (unpackWindows 12 3 5 0x73a602ce2e8b9d12ba2e8ba2e739ce2b9c02b80028000), c3028t⟩
theorem c3028tll_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tll.values = true := by
  decide +kernel
theorem c3028tlr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tlr.values = true := by
  decide +kernel
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2398470830500) c3028tll c3028tlr (by decide +kernel) c3028tll_closed c3028tlr_closed
theorem c3028trl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028trl.values = true := by
  decide +kernel
theorem c3028trr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028trr.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749203371818) c3028trl c3028trr (by decide +kernel) c3028trl_closed c3028trr_closed
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671524173) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 1070781437
noncomputable def c3029tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x42d0281acea0001436b3a80002810000000ca0400039d0281000a00272d0e53800028100000000600b9d800018001720003692a538000281
noncomputable def c3029tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d66ab42d54b59800ab559d66002ad54002aad0b55acea055a13405ada1684d0001685a05405a806e9b9016a055a136b3ada1684d
noncomputable def c3029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14477333) c3029tll c3029tlr
noncomputable def c3029trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c800376d29ca0000e0805ac2d09d9aceb0b42764002806e765acea002a76405aaad09d9000b0b42d54b59c2d0b559d670b42d56b3aaad09d9
noncomputable def c3029trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15a000120c002da16ac22d67685ab0a759da16ac2000a373ab08b598156ac2000a0001a3a7598000aaa2d66000eaea7598156ac2
noncomputable def c3029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2702205518722) c3029trl c3029trr
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704129461077) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5a1602ad0b415680dce00dc00280018000), (unpackWindows 11 3 5 0x2e6b3a80b59d665acea539ca79d4a53940028000), c3029t⟩
theorem c3029tll_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tll.values = true := by
  decide +kernel
theorem c3029tlr_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tlr.values = true := by
  decide +kernel
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14477333) c3029tll c3029tlr (by decide +kernel) c3029tll_closed c3029tlr_closed
theorem c3029trl_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029trl.values = true := by
  decide +kernel
theorem c3029trr_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029trr.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2702205518722) c3029trl c3029trr (by decide +kernel) c3029trl_closed c3029trr_closed
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704129461077) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 1070941437
noncomputable def c3030tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa841854000421061500010830a0400000032810000a530a040000d4a6152bde001e691ef98000a9c000a001e691f3a800018000000000600b3a800018001660002a71ef780079a4
noncomputable def c3030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57c21083d2bdf08420f5ef7aa1083d015ea8420f4af7aa1083d000b08420f4af7a95083d7bdea5420f4002a95083d2bde352a0f5ef78d4a83d015ea5420f4002aa1083d
noncomputable def c3030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23502039101) c3030tll c3030tlr
noncomputable def c3030trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28d4a7b2000aa841ec8057806a7aa2bde000dea9ef780037aa7bde01a9ea9ef98003555000a0001239ef7806a54d000a01a9534af7806a54d0166000d555ef7800048e
noncomputable def c3030trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5480003837bd20000e0caf7c2107c27bdea841f08057c2107c27bdf0841f09ef7a9507c2015ea841f08057a9507c22bde3529f09ef78d4a7c22bdea541f08af7aa107c2
noncomputable def c3030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740362162) c3030trl c3030trr
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128091351101) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1084150829501a9401a80018000), (unpackWindows 7 3 5 0xf7cc059bdef2bde02bc0028000), c3030t⟩
theorem c3030tll_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tll.values = true := by
  decide +kernel
theorem c3030tlr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tlr.values = true := by
  decide +kernel
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23502039101) c3030tll c3030tlr (by decide +kernel) c3030tll_closed c3030tlr_closed
theorem c3030trl_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030trl.values = true := by
  decide +kernel
theorem c3030trr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030trr.values = true := by
  decide +kernel
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740362162) c3030trl c3030trr (by decide +kernel) c3030trl_closed c3030trr_closed
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128091351101) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 1071101437
noncomputable def c3031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d03c400dfff3cfc3ff0031fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c3031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f3230fbc33ff37ccd3f37f0d0c34f0d3334c32
noncomputable def c3031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3031tl c3031tr
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3031t⟩
theorem c3031tl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tl.values = true := by
  decide +kernel
theorem c3031tr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tr.values = true := by
  decide +kernel
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3031tl c3031tr (by decide +kernel) c3031tl_closed c3031tr_closed
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 1068869437
noncomputable def c3032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3ef334c3e0cfbf3e
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3032t⟩
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  decide +kernel
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 3628877437
noncomputable def c3033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff0cfccd30f830fc3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3033t⟩
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  decide +kernel
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 16428877437
noncomputable def c3034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc3ef334c3ef0cfcf103c4cf133f0030f0c3c3cf3f0ccd
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3034t⟩
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  decide +kernel
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 24108877437
noncomputable def c3035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc303e033f8f0330c3f000f1000c3f0303c0f0f0cd
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c3035t⟩
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035t.values = true := by
  decide +kernel
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 1069541437
noncomputable def c3036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f008c3ec0ccffd33f7cfd0ff7ffd
noncomputable def c3036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3036tl c3036tr
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3036t⟩
theorem c3036tl_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tl.values = true := by
  decide +kernel
theorem c3036tr_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tr.values = true := by
  decide +kernel
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3036tl c3036tr (by decide +kernel) c3036tl_closed c3036tr_closed
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 1068933437
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cccfdfff00f1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 16428941437
noncomputable def c3038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff7f03d3c3f7f0fd0c3f000f1000c3f0303c0f00ff1
noncomputable def c3038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c0ccf0ffffff4303e03ff43ffd3fff433fe
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3038t⟩
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038tl.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038tr.values = true := by
  decide +kernel
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 4908949437
noncomputable def c3039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4cfcf3f00f1f0f00fc00c3c3030f30fc
noncomputable def c3039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f0ccccfcff8ffec0f8c3e0ffbffe
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3039t⟩
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  decide +kernel
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 6188949437
noncomputable def c3040tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f1c03c403f1cc3f0f03c0c3f000f13c3c0c0f0f03c000f0000c3f030c03c3f0f0
noncomputable def c3040tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fb30fefcff733fd3cff4303efc3f7f3f13c3f733f1f0fc433f13cfc433fd
noncomputable def c3040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c3040tll c3040tlr
noncomputable def c3040trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff80033cfffbcffe0fff8fffec3ffbf3fe03ffb33fefc3f833fe3cff8cffe
noncomputable def c3040trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3cf0cffc33f33cf3033cf00ffc03f000ff00ccf033f003fc0cf
noncomputable def c3040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c3040trl c3040trr
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3040t⟩
theorem c3040tll_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040tll.values = true := by
  decide +kernel
theorem c3040tlr_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040tlr.values = true := by
  decide +kernel
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c3040tll c3040tlr (by decide +kernel) c3040tll_closed c3040tlr_closed
theorem c3040trl_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040trl.values = true := by
  decide +kernel
theorem c3040trr_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040trr.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c3040trl c3040trr (by decide +kernel) c3040trl_closed c3040trr_closed
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 2) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 11308949437
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc3333cfcf30ff8ffe0cf8f3efcfbffe
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 12588949437
noncomputable def c3042tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c3042tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f4ffdfff43f13ff3ffc03c4cfd
noncomputable def c3042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3042tll c3042tlr
noncomputable def c3042trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cfffe33f83fe3ff8033
noncomputable def c3042trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c3042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3042trl c3042trr
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3042t⟩
theorem c3042tll_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tll.values = true := by
  decide +kernel
theorem c3042tlr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tlr.values = true := by
  decide +kernel
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3042tll c3042tlr (by decide +kernel) c3042tll_closed c3042tlr_closed
theorem c3042trl_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042trl.values = true := by
  decide +kernel
theorem c3042trr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042trr.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3042trl c3042trr (by decide +kernel) c3042trl_closed c3042trr_closed
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 15148949437
noncomputable def c3043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ff8c3e0ffbffe33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3043t⟩
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  decide +kernel
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 17708949437
noncomputable def c3044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcffef0f83fefffbcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3044t⟩
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  decide +kernel
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 18988949437
noncomputable def c3045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cfcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3045t⟩
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  decide +kernel
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 21548949437
noncomputable def c3046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcffef3f4c3e0ffbffe
noncomputable def c3046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3046tl c3046tr
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3046t⟩
theorem c3046tl_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tl.values = true := by
  decide +kernel
theorem c3046tr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tr.values = true := by
  decide +kernel
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3046tl c3046tr (by decide +kernel) c3046tl_closed c3046tr_closed
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 24108949437
noncomputable def c3047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ff8c3e0ffbffe33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3047t⟩
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  decide +kernel
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 25388949437
noncomputable def c3048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30f80f10fc4cfdf0f0cfc00c3c300fc3cfc
noncomputable def c3048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3048t⟩
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tl.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tr.values = true := by
  decide +kernel
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 3628957437
noncomputable def c3049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffc3fff3f3fc0cff0f3fc03ff030fc3c3f0f03c000c3f030fc0f3f0fc
noncomputable def c3049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3ff3f30cfccf3f30cf3ff0fd0c0fbc0fd003c4c0fd3c3f4f033
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3049t⟩
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tl.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tr.values = true := by
  decide +kernel
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
