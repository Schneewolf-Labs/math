import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part174
noncomputable def c829M : Machine 4 := unpackMachine4 18652941257
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66f92816d5c0000e340000003281036b9be5d72adae6f975c00003be4a06ada800375c036a3be5d72ada8000180000000006000da8000180036a000dd72ada8ef975c
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x68003bd56d5a000ef540dae6f15b9036a3bc56e6ada8ef15b9ab6b9bc56e6adadf37cb5036a001d6e40005f37cb5036a01df2d6ada8077cb5036b7cdf2d6ada80075b9
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 490677) c829tll c829tlr
noncomputable def c829trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x869700003bc9a5c00280779666d5601de519b55df37946000b7cde599b575f378e5000a0001039b56e6f9bd56d5a3be6f54006e6f9bd56d5c01de395b55800091e
noncomputable def c829trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b7cdeb2db56df37acb6d5a0002b2c0068077acb6d5a01deb2eada8ef26af036b9bc9abeada80126af001a0002a8c0da80126af036a3bc9abeadae6f26af
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107947671) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1760533461) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x337c8ef9be6e01dc0018000), (unpackWindows 5 3 5 0x55b5036adab40068000), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 490677) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trl.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trr.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107947671) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1760533461) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 18652941277
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf33fff03c333f0f0000c0f030fc0c3f3f0
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff433fd3cff4f0fd003c40ff10c3f403fd
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c830tll c830tlr
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc3ff3000fcff333c0ccf3330cfcc3fce0cf3bcfcef0338fffdf0038300ef0f383033
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 18652941457
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff4f0fdfc0f430fdfc3f4fffc003c4f0fc000c0f0303cff00ff1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03cfc33f30ff3830330ffcffffd0c0383ffdfcff40ffd3fff433ce
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 18652941477
noncomputable def c832tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56752818a6201cea9400000032818a6359d5b300b8d6756cc000039d4a040b880036cc8a6239d5b300b880001800000000060229880001808a62000db300b88e756cc
noncomputable def c832tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1714d6759c5001759d67140058e759c54c5239d67157148e759c54c5359d671531480039c55c52000e7140000073aad8a633acea940b8ceb3aa500013aceab400580039c5
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49526815397) c832tll c832tlr
noncomputable def c832trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1314800089b5c52000226c0000e6e5975c5b3acdd580000006597000159b965d7168073756000b3acdd5800280737564c5a0000c39716800030e4c5a01cdd59316ceb3756
noncomputable def c832trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c533ace2ec005ceb38bb5c5201ce2ec00580738bb4c533ace2ee298d66e4b702e359b92de2988e6e4b78a6200192dc0b880064b702e239b92dd31480738bb
noncomputable def c832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476397211) c832trl c832trr
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089422) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b3a8e759d6601cc0018000), (unpackWindows 6 3 5 0xb8c5310016b8a53148000), c832t⟩
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tll.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tlr.values = true := by
  decide +kernel
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49526815397) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832trl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trl.values = true := by
  decide +kernel
theorem c832trr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trr.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476397211) c832trl c832trr (by decide +kernel) c832trl_closed c832trr_closed
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 2) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089422) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 18653269217
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc03f0f383c23038c3333f40f103f4cf000c3c303fc03fd
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 18653429217
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc03f0f38c0e0338c330ff40f133f4cf000c3c303fc03c2
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 18653909217
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ff0ffc00f1fcc0cf000c3c300cc3cf0
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cc3333cccf0e3ff43c230383ce
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 18654069217
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd0cc40f10cf7cf03fc3f3000c3c3033c3ff0
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3300fc3ce30cc3333f08c0e0308cc20f08f0e
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 18654229217
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ff003c4cfd33c3cf000c3c30fcc0ff0
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc330cccf333038f0e00083020f083ce
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 18654389217
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33300fc3ce0f08c0e30cc0f133f4cf000c3c303fc03fd
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 18654869217
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc03f0f383f23038c330ff40f133f4cf000c3c303fc0ffd
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 18655829217
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33300fc3ce0fc8c0e30cc0f133f4cf000c3c303fc03fd
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 18652957217
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc03ff0ffcff30cfcfd30380f100c3c3033f7c33
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 18717765337
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc023038c33f033c3100c000c30300f1
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 18717765377
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc33f038033f0cc00e03c7c0230c40303033c0cf0c4c0e
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 18717765597
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3300ffc3f30380f1f00bc3c00c0c3cf0c4c33
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 18718621217
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29f25150000f7c94540002ad82810000000ca040003e4a281036a01c9454058bdef7c801623929f60058c94f7c800000000602a5380001800162a7bdf200da8000281
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x21a5c0068000aa3000aa7ca2a8002bdf28aa000b255a3880068e4ab556d4a0000e08002a9ef9450001255b0d4002c94f945000af7be514002800040e
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1877571811613) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24ab3df253e401c9ef7a9ef929e39280018000), (unpackWindows 5 3 5 0x1b5001ada940028000), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1877571811613) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 18718629217
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00e0cc3bf0323c337f0cd0c03800f13c3c4f031000c3f030fc0c7f0f1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3fff0fc0c3f3c0fff03f0f0fcf333fcccff033fcc3830330cccc003f
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 18718637217
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3337ccdf0c80f100c3c30f0c7c0d
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff0cccf3f3ccc3f
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 18718701217
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33ccff300fcfcef0c8c0e3338c33
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 18718709217
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccef038ccef0cbcfdfff4c0ef0f4cf13fc7c3100c3c3003c4cfd
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffff300ffc3ff3cc33333ccc333f3bfcef0ccff3
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 18718717217
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bcfdf0c80f100c3c30f0c4cfd
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc03ff0ffcff
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 18719365337
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff31003c4fc313ff30f0313ccc4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc003f0c0383c0e0c0cffcf2fcfcbff32ff0cbf332fc3cbfff2
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 18719365377
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330e3cc38300efc3c7f032fc03bf031003c7f0cc000c0f0cc3c0c4f0f1
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0fffc3ffc0fc0c3f0f0fff333000fc33330c0cff0333ccccf03f
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 18719365597
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff00ffc3ff3fcc33f0c8c0ef0c403033f3cfc03c7c33
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 18719693217
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e333bc0df0c8c0e03c4cf100c3030f0c7cf1
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff3cc03f30cfc3333ccc3f
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 18781765337
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e30cc0f100c000c3033c02
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 18781765377
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f0038c0e00cc0023008c0c00c000c03c7c02
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 18781765537
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ef008c0e03c4ffcfff03f1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffff300ffc3ff3cfc3333cffcef338fce30ccff3
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 18781765577
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203c7c02fc0833c00c033030f0f3c
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333ccc0cef308c0e3c38c33
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 18782621217
noncomputable def c859tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d0cc340c31003c40c0d3ffc3fff0ff3c0f3f0fcfc00031
noncomputable def c859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c859tll c859tlr
noncomputable def c859trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30323c0c8f3cd0ff34ffcd0f334fccd0fc3430cd3c33433cd
noncomputable def c859trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c0e0c0cc3c330fcc8ff323f0c833323ccc8300e
noncomputable def c859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c859trl c859trr
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c859t⟩
theorem c859tll_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tll.values = true := by
  decide +kernel
theorem c859tlr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tlr.values = true := by
  decide +kernel
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c859tll c859tlr (by decide +kernel) c859tll_closed c859tlr_closed
theorem c859trl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trl.values = true := by
  decide +kernel
theorem c859trr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trr.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c859trl c859trr (by decide +kernel) c859trl_closed c859trr_closed
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 18782637217
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f0c8c0ef038ccd00c3c3003c7ccd
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f33cfcf300ffc3f
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 18782701217
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333bcce303bffdf0cbc0e0ff4cfdf3f40f100c3c300fc4ffd
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffcf33fcfc33ff38c3333cfff3
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 18782709217
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30333cf3bf3cefc33bf00e3c33833cefc0cbf0fd3c0c800f1000c3f0303c3f4300e
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f0fcfcff3ffccfc333f3ccfc0f3f3c0fff3f3000fc33f33c3cff0f33cfcff03f
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 18782717217
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff00ffc3ff3fcc33f0c8c0e33f4030f0c00f1f3f7c33
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 18783365337
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc03f3c3bff23038c33fcc80f1f0c8ccc00c030c3f33cf2
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 18783365377
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbfcc03c43f13333ccc00c00f00330fcc
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c3bcf20cc8f32fccbff2
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccffce333bcce3f38033
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff3ccff3ffccc3f
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 18783365537
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333bcce30383f1f0cbc0efff03fc3ff0cfc00c03f0f3f00f1
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffcf33fcfc33ff38c3333cfff3
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 18783365577
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccef038cce3fc8cf20fc8c0e0fc43fc03c4cfc00c03f0f3f3c32
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffff300ffc3ff3cc33333ccc333f3bfcef0ccff3
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 18973285357
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc038c0e30cc0f100c00cc0cc4cc2
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 18973445357
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f30cc03ff30b0f13308c0efcc73313cc70cc00c00cc0cc40f1
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 18973125377
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3038c3303c40300330302
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 18974725377
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3830e3c38c0e3fc4332f038cf13f300f1333003003c00cc0f303f1
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cffff3f3ccff300fff33f0ccf3300cfcce3f3bfce30cccf3
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 18974885377
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3830e3c38c0e33c8ff2f0383f13f300f1333003003c00cc0f30332
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cffff3f3ccff300fff33f0ccf3300cfcce3f3bfce30cccf3
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 18972869437
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff00f10fc43fc03f0cfcf3f0ffc
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc38cce3f3830e3f37fcd3038f0e
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00fcc3ff0fccf3f0ccf33fcccff3
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 18972949437
noncomputable def c874tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c874tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfff00f10fc43fc03f0cfcf3f0ffc
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c874tll c874tlr
noncomputable def c874trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f38fceff38f0e3ff7ffd3038cce
noncomputable def c874trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fc33f3cfcff33ccccf3f3cfff3
noncomputable def c874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c874trl c874trr
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c874t⟩
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tll.values = true := by
  decide +kernel
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tlr.values = true := by
  decide +kernel
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874trl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874trl.values = true := by
  decide +kernel
theorem c874trr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874trr.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c874trl c874trr (by decide +kernel) c874trl_closed c874trr_closed
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 18973445577
noncomputable def c875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c00f003f3cfc
noncomputable def c875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f3bfce30cccce0f08c0e3c383ce
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c875tll c875tlr
noncomputable def c875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30ffcf33ccff3333ccff3
noncomputable def c875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c875t⟩
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tll.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tlr.values = true := by
  decide +kernel
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trl.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trr.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 18975045577
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff383ce3f38f0e0fc43f23038cce
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff33f0cc3333ccccf3
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 19100965257
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00338303300ccc0cc2000c0030c003c4300e
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 19100965457
noncomputable def c878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330833f10ffc400f1000c0033c03cf030f1
noncomputable def c878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3833ce3cf38f0ce3c03800ce0c33803ce
noncomputable def c878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c878tll c878tlr
noncomputable def c878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc30f33c3cc03333ff3830333c0cc0f33
noncomputable def c878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc303f0ffccfff3000fc033f
noncomputable def c878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c878trl c878trr
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c878t⟩
theorem c878tll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tll.values = true := by
  decide +kernel
theorem c878tlr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlr.values = true := by
  decide +kernel
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c878tll c878tlr (by decide +kernel) c878tll_closed c878tlr_closed
theorem c878trl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trl.values = true := by
  decide +kernel
theorem c878trr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trr.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c878trl c878trr (by decide +kernel) c878trl_closed c878trr_closed
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 19101133217
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c3800d0c340c20fc00f100c033003c03f1
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccf33fcc03f30cc33333383ce3f38f33
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 19102565257
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x338300ecc03b330e303c4ccf1000c0330c003c40cf2
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330ff3333000fcc03fcc0cc033303338ccce0c0cc3333
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 19102565457
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e3cfc4fff1033c800f1000c0333c0fcf0f0f1
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcefcf380fce0ff3833ce00338f0cefc338f3ce
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3fc3cc33f33cfcc0f330c0cff03300cccf0f3
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f3ccfc0f3f0fcfcf03f3ffcffff3000fc333f
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 19102733217
noncomputable def c882tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c70f000c3030ccc33f0
noncomputable def c882tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333bf0e033bc0e3c340f23038f0e
noncomputable def c882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c882tll c882tlr
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cffff3f3ccff300fff330cccf3330cc3ce3f3bfcef0cccf3
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882tll_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tll.values = true := by
  decide +kernel
theorem c882tlr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tlr.values = true := by
  decide +kernel
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c882tll c882tlr (by decide +kernel) c882tll_closed c882tlr_closed
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 23132965257
noncomputable def c883tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c003300c0c300f000c3030ccc30f0
noncomputable def c883tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02cfc4ff13008cf10cc40f1c3c43f1
noncomputable def c883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c883tll c883tlr
noncomputable def c883trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccefc380cec33bc0ec308cc23038f0e
noncomputable def c883trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f30fc33fccfc03f0c0f3033c0f03f
noncomputable def c883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c883trl c883trr
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c883t⟩
theorem c883tll_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tll.values = true := by
  decide +kernel
theorem c883tlr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tlr.values = true := by
  decide +kernel
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c883tll c883tlr (by decide +kernel) c883tll_closed c883tlr_closed
theorem c883trl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883trl.values = true := by
  decide +kernel
theorem c883trr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883trr.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c883trl c883trr (by decide +kernel) c883trl_closed c883trr_closed
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 23196965257
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f0338c0ef03830330080f133c400c00c303000c40c2
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 23260965257
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f0338c0ef03830330080f133c400c00c303000c40c2
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 23324965257
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f030c03f0338c0ef03830330080f133c400c00c303000c40c2
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 23452965257
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x36ae87d6784dab800030201b40002e84000315128136ae000e66406d3d8aba1000cc5234f357c3d0fab0000c00234f00003d8a898000000006035730000180d5f0043eac00000003281
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x36ae87a1f3c00321ec56b0000c521e5c06d3d0f65e00000021e5cdab80087cfd5e6f43d158002bd8a446d5e6043d15b579800040e0000a43cc08002800040e36ae87b30a806d010f65e
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1110786) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x7a1e043d0f63d8a43d0c5200040000), (unpackWindows 4 3 5 0x1b46d5c0030000), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1110786) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 23516965257
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f10c0080c31003c430f1333c0000c000c0c030303c00031
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0ccfcfcce00c0c003f00338f0ce00308300e3c0380cce
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 23580965257
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc700c0c3330cccc30f000c30300cc000c
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c008c023c08ff103c70f133c4002
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bf0e033b0ce303bc0e330800ec038f0e
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00ff03f30ff303c00cc030c0cf03
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 23644965257
noncomputable def c890tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c03030ccc330f000c3030ccc000c
noncomputable def c890tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308f020308ff103c70f133c4c02
noncomputable def c890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c890tll c890tlr
noncomputable def c890trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cef33bf0e303bc0e3c380ce
noncomputable def c890trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff03f30fcf03300c303cc0c03f
noncomputable def c890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c890trl c890trr
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c890t⟩
theorem c890tll_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tll.values = true := by
  decide +kernel
theorem c890tlr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tlr.values = true := by
  decide +kernel
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c890tll c890tlr (by decide +kernel) c890tll_closed c890tlr_closed
theorem c890trl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890trl.values = true := by
  decide +kernel
theorem c890trr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890trr.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c890trl c890trr (by decide +kernel) c890trl_closed c890trr_closed
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 23836965257
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f0338c0ef03833330080f133c400c00c303000c40c2
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 23900965257
noncomputable def c892tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc430ccc30031c3c000c00c3030ccc300c
noncomputable def c892tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308f02030b0c23fc7ff1c3c4cf1f3c4c02
noncomputable def c892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c892tll c892tlr
noncomputable def c892trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccccef338333fc380ce303bc0e3c3b0ce
noncomputable def c892trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ffccc03fc0ffc3f
noncomputable def c892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c892trl c892trr
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c892t⟩
theorem c892tll_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tll.values = true := by
  decide +kernel
theorem c892tlr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tlr.values = true := by
  decide +kernel
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c892tll c892tlr (by decide +kernel) c892tll_closed c892tlr_closed
theorem c892trl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892trl.values = true := by
  decide +kernel
theorem c892trr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892trr.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c892trl c892trr (by decide +kernel) c892trl_closed c892trr_closed
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 23964965257
noncomputable def c893tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c430ccc30031c3c000c00c3030ccc300c
noncomputable def c893tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2ffc4c0233c7cf13fc4f02
noncomputable def c893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c893tll c893tlr
noncomputable def c893trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcce0ccf333033b0cef038f0efc38cce
noncomputable def c893trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f33cfcf300ffc3f
noncomputable def c893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c893trl c893trr
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c893t⟩
theorem c893tll_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tll.values = true := by
  decide +kernel
theorem c893tlr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tlr.values = true := by
  decide +kernel
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c893tll c893tlr (by decide +kernel) c893tll_closed c893tlr_closed
theorem c893trl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893trl.values = true := by
  decide +kernel
theorem c893trr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893trr.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c893trl c893trr (by decide +kernel) c893trl_closed c893trr_closed
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 24156965257
noncomputable def c894tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c300031c3030c00c03030cc0c00030c0f0333c0cc30000c0c03030cc3000c
noncomputable def c894tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0083c020f3c70cf1333c433f10c3c400f1c03c40331030c70c31c0cc40cf1
noncomputable def c894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c894tll c894tlr
noncomputable def c894trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33b00ceccc38fc0e0cc38f30e3c0383cc20c038c0c20030b00c20c3083c0e
noncomputable def c894trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc333fc30fc303f030fccc3f000ff033330cccfcce0333b0cce00ccf003f
noncomputable def c894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c894trl c894trr
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xccc00), c894t⟩
theorem c894tll_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tll.values = true := by
  decide +kernel
theorem c894tlr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tlr.values = true := by
  decide +kernel
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c894tll c894tlr (by decide +kernel) c894tll_closed c894tlr_closed
theorem c894trl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894trl.values = true := by
  decide +kernel
theorem c894trr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894trr.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c894trl c894trr (by decide +kernel) c894trl_closed c894trr_closed
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 24220965257
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08ff1300b0f10cc40f133c730cc03030cc3c0030c0c33300030031
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cff03f30fcf330ccf33300ff0cefc380cef03b0c23308c0e3c3bcce
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 24284965257
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30830f10c0080031000c0c0300003000f1
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc0ff3000fc0cf33c03800ce00ccc03f3
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 23196965297
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f0c0c03f0338c0ef03800330080f133c400c00c303000c40c2
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 23516965297
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0083302003c430f10cfc4000c000c4c0f0000c0c030333c00c31
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0ccfc000300c0c003f3c3380cce0c038f00e00338fcce
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 23452965357
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1300803103c4cf1c3c000c00c3030ccc030c
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffcce0c0c03f3c3bf0e0308c0ef0380ce
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 23516965357
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1300803103c4cf1c3c000c00c3030ccc030c
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffcce0c0c03f3c3bf0e0308c0ef0380ce
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 24092965357
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff13008cf100c40f10fc70f0003333000c303003c030c
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03ff33833330fff0e033bc0e0308c0e3c38cce
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 24156965357
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1300803103c4cf1c3c000c00c3030ccc030c
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffcce0ccc03f3c3bf0e0308c0ef0380ce
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 23516965397
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008f0203c4cf13fc400c0c3333000c3030c3c0031
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0030c0c03ffc380ce303bc0e3c3bcce
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 23069013437
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3038f0e0f340f103340c200f0cf03fc033000c0c303cc033c
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 23069021437
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc703c00c0c3000f0331
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff308c0e00ff0c203370cd0308cc2
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 23069029437
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff000f033c03c0cf000c0c303cc03f0
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccce3f3803f0308c0e03343cd0c08f0e
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 23069093437
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc003c0cf0cf000c0c303cc03f0
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce00fcc0e03f43fd0308f0e
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 23069101437
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100f033c03c4cf000c0c303cc0ff0
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce00fcf0e0ff40c23038cce
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 23132965457
noncomputable def c909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc703c0cf333c03c30f000c3030ccc003c
noncomputable def c909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bff1f00bf020fc73f1c3c4cf1f3c4ff1
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c909tll c909tlr
noncomputable def c909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0c0c0cec338ccef038f0e330bcc2303bf0e
noncomputable def c909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f3c0ff0300ffc3f
noncomputable def c909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c909trl c909trr
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tll.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tlr.values = true := by
  decide +kernel
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909trl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909trl.values = true := by
  decide +kernel
theorem c909trr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909trr.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c909trl c909trr (by decide +kernel) c909trl_closed c909trr_closed
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 23196965457
noncomputable def c910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc433cccf0c31c3c003c00c3030ccc303c
noncomputable def c910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bf02030b0c23fc7ff1c3c4cf1f3c7c02
noncomputable def c910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c910tll c910tlr
noncomputable def c910trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0cccef338303fc380ce303bc0e3c3b0ce
noncomputable def c910trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ffc0c03fc0ffc3f
noncomputable def c910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c910trl c910trr
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tll_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tll.values = true := by
  decide +kernel
theorem c910tlr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tlr.values = true := by
  decide +kernel
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c910tll c910tlr (by decide +kernel) c910tll_closed c910tlr_closed
theorem c910trl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910trl.values = true := by
  decide +kernel
theorem c910trr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910trr.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c910trl c910trr (by decide +kernel) c910trl_closed c910trr_closed
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 23260965457
noncomputable def c911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc433cccf0c31c3c003c00c3030ccc303c
noncomputable def c911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bf02030b0c23fc7ff1c3c4cf1f3c7c02
noncomputable def c911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c911tll c911tlr
noncomputable def c911trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0cccef338303fc380ce303bc0e3c3b0ce
noncomputable def c911trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ffc0c03fc0ffc3f
noncomputable def c911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c911trl c911trr
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tll_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tll.values = true := by
  decide +kernel
theorem c911tlr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tlr.values = true := by
  decide +kernel
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c911tll c911tlr (by decide +kernel) c911tll_closed c911tlr_closed
theorem c911trl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911trl.values = true := by
  decide +kernel
theorem c911trr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911trr.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c911trl c911trr (by decide +kernel) c911trl_closed c911trr_closed
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 23324965457
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c433cccf0c31c3c003c00c3030ccc303c
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2ffc7c0233c7cf13fc7f02
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0fcce0c0f303033b0cef038f0efc38cce
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f030f0c300ffc3f
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 23452965457
noncomputable def c913tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3ccf0000f3c03cf30c3c330000c3c030030c3c0f0
noncomputable def c913tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c31f0cf03031cc0c7fc3c0f0f33c3c3f0f0033c
noncomputable def c913tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248892) c913tlll c913tllr
noncomputable def c913tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c730f13c3c7f0f1fccc400f10ccc733313ccc430f1
noncomputable def c913tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c23f008f3020030bf3f13f3c7fcf13cfc4f002
noncomputable def c913tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c913tlrl c913tlrr
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c913tll c913tlr
noncomputable def c913trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc383c0e3f03bfc0e0c038f00e03308fcc2ff30bf00e
noncomputable def c913trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccefc3380ccef333b30ce0033bc0ce0c338f0ce
noncomputable def c913trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c913trll c913trlr
noncomputable def c913trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc303fcc0fcf03f3cc0ff3033f33bfcce00c0c003f
noncomputable def c913trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0ccff333f3ccfc033fcf0fcfc3fff0ffc33f
noncomputable def c913trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15423) c913trrl c913trrr
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 6 3 2 0xfcfcc3f00), c913t⟩
theorem c913tlll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlll.values = true := by
  decide +kernel
theorem c913tllr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tllr.values = true := by
  decide +kernel
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248892) c913tlll c913tllr (by decide +kernel) c913tlll_closed c913tllr_closed
theorem c913tlrl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlrl.values = true := by
  decide +kernel
theorem c913tlrr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlrr.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c913tlrl c913tlrr (by decide +kernel) c913tlrl_closed c913tlrr_closed
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trll.values = true := by
  decide +kernel
theorem c913trlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trlr.values = true := by
  decide +kernel
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c913trll c913trlr (by decide +kernel) c913trll_closed c913trlr_closed
theorem c913trrl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trrl.values = true := by
  decide +kernel
theorem c913trrr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trrr.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15423) c913trrl c913trrr (by decide +kernel) c913trrl_closed c913trrr_closed
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 23516965457
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x13318140400060002a14c000000003140400004d02050100058a4d084f0015e00a4db400000000000c0217460000030000578a8936cc0015e4ca4db40
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2175500000a0e1a17400001808000000a4c602000140000283800052936d57900684000074a405a100a4dd41016853293750400058936d579
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 114748641301785) c914tll c914tlr
noncomputable def c914trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x684029341d8015500a4ca6e00555329329b801552a24ca6e5a174a4ca8939685d8932a24e00001340f5868000529341e225a174000a8938000589331e62
noncomputable def c914trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x629340f870000224cc616c05a100a893770168532a24ddc00052932935700000a4d0200c0000000293171a174000a4d5c000589329357
noncomputable def c914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95196335238) c914trl c914trr
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1285869590) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x132a200a88a8934ca4c02932934224cc89328a4ca000280000), (unpackWindows 7 3 6 0x5a100684685d000580006000140000), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 114748641301785) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914trl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trl.values = true := by
  decide +kernel
theorem c914trr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trr.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95196335238) c914trl c914trr (by decide +kernel) c914trl_closed c914trr_closed
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 2) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1285869590) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 23580965457
noncomputable def c915tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4c310cf333c3cc70f000f033000c3030ccc303c
noncomputable def c915tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc2fc080c2c30b002300bff1f3c4ff1000bc02
noncomputable def c915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c915tll c915tlr
noncomputable def c915trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc03333bcce000ff0e033bc0ec038c0e3c3b0ce
noncomputable def c915trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfc03fc0fcf030c0f303fc0cc3f
noncomputable def c915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c915trl c915trr
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c915t⟩
theorem c915tll_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tll.values = true := by
  decide +kernel
theorem c915tlr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tlr.values = true := by
  decide +kernel
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c915tll c915tlr (by decide +kernel) c915tll_closed c915tlr_closed
theorem c915trl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915trl.values = true := by
  decide +kernel
theorem c915trr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915trr.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c915trl c915trr (by decide +kernel) c915trl_closed c915trr_closed
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 23644965457
noncomputable def c916tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c433cccf0c31c3c003c00c3030ccc303c
noncomputable def c916tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc230380c2c308cc2ffc7c0233c7cf13fc7f02
noncomputable def c916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c916tll c916tlr
noncomputable def c916trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c030c0c003c00cc03c338cce3c3bf0e033bcce
noncomputable def c916trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f3c0ff0300ffc3f
noncomputable def c916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c916trl c916trr
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tll_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tll.values = true := by
  decide +kernel
theorem c916tlr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tlr.values = true := by
  decide +kernel
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c916tll c916tlr (by decide +kernel) c916tll_closed c916tlr_closed
theorem c916trl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916trl.values = true := by
  decide +kernel
theorem c916trr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916trr.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c916trl c916trr (by decide +kernel) c916trl_closed c916trr_closed
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 23836965457
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc433cccf0c31c3c003c00c3030ccc303c
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bf02030b0c23fc7ff1c3c4cf1f3c7c02
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c917tll c917tlr
noncomputable def c917trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccccef338333fc380ce303bc0e3c3b0ce
noncomputable def c917trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ffccc03fc0ffc3f
noncomputable def c917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c917trl c917trr
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917trl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917trl.values = true := by
  decide +kernel
theorem c917trr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917trr.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c917trl c917trr (by decide +kernel) c917trl_closed c917trr_closed
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 23900965457
noncomputable def c918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc433cccf0c31c3c003c00c3030ccc303c
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bf02030b0c23fc7ff1c3c4cf1f3c7c02
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccccef338333fc380ce303bc0e3c3b0ce
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ffccc03fc0ffc3f
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tll.values = true := by
  decide +kernel
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 23964965457
noncomputable def c919tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c433cccf0c31c3c003c00c3030ccc303c
noncomputable def c919tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc2ffc7c0233c7cf13fc7f02
noncomputable def c919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c919tll c919tlr
noncomputable def c919trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcce0ccf333033b0cef038f0efc38cce
noncomputable def c919trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f33cfcf300ffc3f
noncomputable def c919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c919trl c919trr
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c919t⟩
theorem c919tll_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tll.values = true := by
  decide +kernel
theorem c919tlr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tlr.values = true := by
  decide +kernel
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c919tll c919tlr (by decide +kernel) c919tll_closed c919tlr_closed
theorem c919trl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919trl.values = true := by
  decide +kernel
theorem c919trr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919trr.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c919trl c919trr (by decide +kernel) c919trl_closed c919trr_closed
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 24092965457
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001038000011130200017444c0814e8111cb901ba000328406ec557ca137720000c080002ae3281000caba3b100000003281002888bbad00000000180ee4c00006000004557180000c0023b10ddc8003999
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc88b9bdc06ec55a8e7053a047a39cddc80088cf0000aba225c0006a2ab9b0001e8aaf4c00a23d157601ba0445d980032b515763773a8ab578002c55740e0001173686a9dc8008f463773e8ab5780000008897
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4095653970958) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x23d156a2aba3d156a204451177a2ad454aba00040000), (unpackWindows 6 3 5 0x14e80dd377200500030000), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4095653970958) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 24220965457
noncomputable def c921tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc433cccf0c31c3c003c00c3030ccc303c
noncomputable def c921tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bf02030b0c23fc7ff1c3c4cf1f3c7c02
noncomputable def c921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c921tll c921tlr
noncomputable def c921trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccccef338333fc380ce303bc0e3c3b0ce
noncomputable def c921trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ffccc03fc0ffc3f
noncomputable def c921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c921trl c921trr
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921tll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tll.values = true := by
  decide +kernel
theorem c921tlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlr.values = true := by
  decide +kernel
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c921tll c921tlr (by decide +kernel) c921tll_closed c921tlr_closed
theorem c921trl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trl.values = true := by
  decide +kernel
theorem c921trr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trr.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c921trl c921trr (by decide +kernel) c921trl_closed c921trr_closed
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 24284965457
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa000143bbba800050e05ba054f704ddd80003020000054cc0800000032813776000ea6400b2a70ebc00000000603bb30000180000c002bb3006e8000da9
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ba057a7bc0032a707f70000002a65cddd800a9d70001e9b336c00065294830000cca520c00b2bd3676b776002bd3806e815386e000094a520c0004d99483
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81853210) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x57a6ccabd302a6a9c3d36000a665394a52948000), (unpackWindows 6 3 5 0x16e80dd377600580030000), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81853210) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 23452965477
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c020cfc430020c3c40c3c003c43cf1333c0c330303c00c30000c0c030330c0003c
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f0c0fc3c3f00c0c0cce3f338003f00338fc0e3cc38f00e00308300e0f038f0ce
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 2) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 23516965477
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30020cc0800f10c3c433f1333c0003c000c0c030303c00c31
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc0303000fc303f3c3380cce0c038f00e00338fcce
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part174
