import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c527M : Machine 4 := unpackMachine4 429989297
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x80f100340cd3030f0c00c0c303cc0031
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f303fc0f0c33cfb0030c08f0230fbc03
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 430149297
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f10334c0c00c0c303cc0f0c
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03c30fc0330f8f3ec00f303
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 430309297
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc080f10334c0c00c0c303cc0f0c
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03c30fc033cf8003c00f303
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 430629297
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc030f3433230f8c0c03c4cf000c0c303fc00cd
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 430789297
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd33c40cdfc3030c3c300f13030f30fcc3c3000c0c300cc3c0c
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3030f303fc0f0c3c00cf3efcfbc3e0cc8c3e0cfbc03
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 430949297
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccdfc3030c3c300f13030f30fcc3c3000c0c300cc3c0c
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3030f303fc0f0c3c00cf3efcfbc3e33c8c3e0cfbc03
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 431109297
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8f0c03c40cd3cc0c0c00c0c300cc030c
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330f3033cfb003f00ff03
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 431589297
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03c30fc033cfb003cc0c33203c40cd303003030c0f303c30c3e
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 431749297
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80cd0cc80f23030f0c00c0c303cc00f1
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3c30fcc3cf0f3033cfb003f00ff03
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 431909297
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323c300f10334f3000c0c300cc0c0c
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c30f3033cfb003f00ff03
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 428877297
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03c30c303c00fc03cc0cc3e03c40cd303003030c0f303c30f3e
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 2988933297
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc40fcc003c403f0000c030303c3c0300c
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cf0033c33c33fe003f433fd0c0f8c003
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 4268933297
noncomputable def c539tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac1cd5b6090a9ab56d824aa5cd5b6090b07356d824741cd5b6090002b56d8242a5cd5b6090000496d18000000000600000356d180000a001a091c97356d824
noncomputable def c539tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d07496d824ac1d25b6091c97496d824aa5d25b6090b07496d824ac2ad5b6090002c96d824aa6ad5b6090b0ab56d824742ad5b6090a97496d824
noncomputable def c539tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965674649636) c539tllll c539tlllr
noncomputable def c539tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d070012824ac1c004a091c970012824aa5c004a090b070012824742b25b6092b0ac96d824726b25b6092a9ac96d8242c2b25b6090a970012824
noncomputable def c539tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb07356d5c0741cd5b5700a97356d5c0725cd5b5702a97356d5c0742a004a092b0a8012824726a004a092a9a80128242c2a004a090002b56d5c0
noncomputable def c539tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728668121124) c539tllrl c539tllrr
noncomputable def c539tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728745039908) c539tlll c539tllr
noncomputable def c539tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c1d25b5701d07496d5c02a5d25b5701c97496d5c0aa5d25b5701d0ab56d5c0ac2ad5b5702a9ab56d5c02a6ad5b5701c9ab56d5c02c2ad5b5700002c96d5c0
noncomputable def c539tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a9700125c02c1c004970000280125c02a5c0049701c9700125c02c2b25b5701d0ac96d5c02a6b25b5701c9ac96d5c0aa6b25b5702b0ac96d5c0
noncomputable def c539tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956893541824) c539tlrll c539tlrlr
noncomputable def c539tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dab6950000092da56b0a80125c00000000ca040002da3281aa6a0049700b0a80125c0ac1c0049700a9a80125c0726a0049701d0a80125c0
noncomputable def c539tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54824bab94b92092eae60e82dabab94d60b6aeae61582dabab98552b6aeae40582dabab94b92b6aeae60e4adabab94d52b6aeae52e82dabab9
noncomputable def c539tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22730685113) c539tlrrl c539tlrrr
noncomputable def c539tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994743948736) c539tlrl c539tlrr
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956872570304) c539tll c539tlr
noncomputable def c539trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d52b6adb56154adab6d50152b6adb552e4adab6d58392b6adb560e8024bab94d60092eae4058024bab94d52092eae6154824bab94ba0092eae6158024bab9
noncomputable def c539trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58024b6d54ba0092db560e4824b6d54d52092db56154824b6d58560b6adb54054824b6d54ba0b6adb560e82dab6d54d60b6adb552e4824b6d5
noncomputable def c539trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23670208213) c539trlll c539trllr
noncomputable def c539trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d07356d4aeac1cd5b52b9c97356d4aeaa5cd5b52b8b07356d4ae000ad5b5238002c96d48e4d60092db56158024b6d5000a0001238a97356d4ae
noncomputable def c539trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d07496d4aeac1d25b52b9c97496d4aeaa5d25b52b8b07496d4ae742ad5b52bab0ab56d4ae726ad5b52baa9ab56d4ae2c2ad5b52b8a97496d4ae
noncomputable def c539trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728724067502) c539trlrl c539trlrr
noncomputable def c539trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261302687445) c539trll c539trlr
noncomputable def c539trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d0700124aeac1c00492b9c9700124aeaa5c00492b8b0700124ae742b25b52bab0ac96d4ae726b25b52baa9ac96d4ae2c2b25b52b8a9700124ae
noncomputable def c539trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20e4adab7374d52b6adcdc058000091b0152b6adcdd2e4adab737742a00492bab0a80124ae726a00492baa9a80124ae2c2a00492b80548000303
noncomputable def c539trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728668120238) c539trrll c539trrlr
noncomputable def c539trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2154824b7370160092dcdd2e4824b7378392092dcdd354824b7374d60b6adcde1582dab7370160b6adcdd2e82dab73783a0b6adcdc054824b737
noncomputable def c539trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1358000094b8560000252e154800094b4ba0000252e0e8000094b4b92000252e0e4800094b83a0092dcdd358024b7378560092dcdd354800094b
noncomputable def c539trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1299230013239) c539trrrl c539trrrr
noncomputable def c539trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290473416503) c539trrl c539trrr
noncomputable def c539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728745039022) c539trl c539trr
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2260363164345) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9496d6ada092d6d58000), (unpackWindows 24 3 5 0xac2ae854b0ad535726a54d615826b083a09740058560e741c583aa97392e2a5d0aa5354c1c94b9202a40028000), c539t⟩
theorem c539tllll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tllll.values = true := by
  decide +kernel
theorem c539tlllr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlllr.values = true := by
  decide +kernel
theorem c539tlll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965674649636) c539tllll c539tlllr (by decide +kernel) c539tllll_closed c539tlllr_closed
theorem c539tllrl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tllrl.values = true := by
  decide +kernel
theorem c539tllrr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tllrr.values = true := by
  decide +kernel
theorem c539tllr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728668121124) c539tllrl c539tllrr (by decide +kernel) c539tllrl_closed c539tllrr_closed
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728745039908) c539tlll c539tllr (by decide +kernel) c539tlll_closed c539tllr_closed
theorem c539tlrll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlrll.values = true := by
  decide +kernel
theorem c539tlrlr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlrlr.values = true := by
  decide +kernel
theorem c539tlrl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956893541824) c539tlrll c539tlrlr (by decide +kernel) c539tlrll_closed c539tlrlr_closed
theorem c539tlrrl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlrrl.values = true := by
  decide +kernel
theorem c539tlrrr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlrrr.values = true := by
  decide +kernel
theorem c539tlrr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22730685113) c539tlrrl c539tlrrr (by decide +kernel) c539tlrrl_closed c539tlrrr_closed
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994743948736) c539tlrl c539tlrr (by decide +kernel) c539tlrl_closed c539tlrr_closed
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956872570304) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539trlll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trlll.values = true := by
  decide +kernel
theorem c539trllr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trllr.values = true := by
  decide +kernel
theorem c539trll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23670208213) c539trlll c539trllr (by decide +kernel) c539trlll_closed c539trllr_closed
theorem c539trlrl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trlrl.values = true := by
  decide +kernel
theorem c539trlrr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trlrr.values = true := by
  decide +kernel
theorem c539trlr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728724067502) c539trlrl c539trlrr (by decide +kernel) c539trlrl_closed c539trlrr_closed
theorem c539trl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261302687445) c539trll c539trlr (by decide +kernel) c539trll_closed c539trlr_closed
theorem c539trrll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trrll.values = true := by
  decide +kernel
theorem c539trrlr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trrlr.values = true := by
  decide +kernel
theorem c539trrl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728668120238) c539trrll c539trrlr (by decide +kernel) c539trrll_closed c539trrlr_closed
theorem c539trrrl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trrrl.values = true := by
  decide +kernel
theorem c539trrrr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trrrr.values = true := by
  decide +kernel
theorem c539trrr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1299230013239) c539trrrl c539trrrr (by decide +kernel) c539trrrl_closed c539trrrr_closed
theorem c539trr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290473416503) c539trrl c539trrr (by decide +kernel) c539trrl_closed c539trrr_closed
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728745039022) c539trl c539trr (by decide +kernel) c539trl_closed c539trr_closed
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2260363164345) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 10668933297
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0fc40fd30f8c0c3c30f3000c0c300fc00f1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfff0fc0ffc3f0c3f30f303c00fc03fc0f3c3
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 17068933297
noncomputable def c541tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a5f25d6090b0780128247c1e004a090002c975824000a001a090a97801282400000000600000496d180000155b4601e978012824
noncomputable def c541tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9780125c02c1f55d6091f07d575824000a0049700a97d5758242c1f25d6091f07c975824000b55d6091e97d575824
noncomputable def c541tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102329301028) c541tlll c541tllr
noncomputable def c541tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a5f55d5701f07c9755c0000b55d5700a97d5755c02a5f25d5701e97c9755c02c1e0049701f0780125c0000b25d5700b07c9755c0
noncomputable def c541tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58024babd0152092eaf52f4824babd83d2092eaf4000024b6957c1f55d570000000032810000b68ca040002eab695
noncomputable def c541tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 758017119680) c541tlrl c541tlrr
noncomputable def c541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102252348864) c541tll c541tlr
noncomputable def c541trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb55b523a0f82eababd000a0001238002c96d48e83d2baaeaf40582eababd83e0092eaf4054aeababd4bd2baaeaf52f82eababd
noncomputable def c541trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e97d5754ae2c1f25d52b9f07c9754ae2a5f55d52b8a97c9754ae7a5e00492b8b0780124ae7c1e00492b9e97c9754ae
noncomputable def c541trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727862813870) c541trll c541trlr
noncomputable def c541trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20f8000094b4bd2000252e0f4800094b4be0000252c054824b7b77c1f55d52b805480003030160000246c054aeab7b7
noncomputable def c541trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20f82eab7d783d2baadf5c0582eab7d74be0baadf5e0f8024b7d783d2092df5c058024b7d74be0092df5d2f4aeab7d7
noncomputable def c541trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302585456599) c541trrl c541trrr
noncomputable def c541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 758017119406) c541trl c541trr
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303524981437) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaaeb25d4009556d92dabaac1258000), (unpackWindows 12 3 5 0x83e097c00583e0f2c1ef4bca97c1e94bd202a40028000), c541t⟩
theorem c541tlll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlll.values = true := by
  decide +kernel
theorem c541tllr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tllr.values = true := by
  decide +kernel
theorem c541tll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102329301028) c541tlll c541tllr (by decide +kernel) c541tlll_closed c541tllr_closed
theorem c541tlrl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlrl.values = true := by
  decide +kernel
theorem c541tlrr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlrr.values = true := by
  decide +kernel
theorem c541tlr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 758017119680) c541tlrl c541tlrr (by decide +kernel) c541tlrl_closed c541tlrr_closed
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102252348864) c541tll c541tlr (by decide +kernel) c541tll_closed c541tlr_closed
theorem c541trll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trll.values = true := by
  decide +kernel
theorem c541trlr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trlr.values = true := by
  decide +kernel
theorem c541trl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727862813870) c541trll c541trlr (by decide +kernel) c541trll_closed c541trlr_closed
theorem c541trrl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trrl.values = true := by
  decide +kernel
theorem c541trrr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trrr.values = true := by
  decide +kernel
theorem c541trr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302585456599) c541trrl c541trrr (by decide +kernel) c541trrl_closed c541trrr_closed
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 758017119406) c541trl c541trr (by decide +kernel) c541trl_closed c541trr_closed
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303524981437) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 23468933297
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcffc00ccfe3ffbc0303f40f10fc43f000c0c303030c3e
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 429269297
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030f08c3ec00c0f100c0c3030300fd
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 429909297
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23c300f103f4f3000c0c300cc0c0c
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3c30fcc3cf0f3033cfb003f00ff03
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 430069297
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc233080f10cf40fd3030f0c00c0c303cc0331
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3ff0ff03c30fcc3c00fc033f08c3e3cfb303
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 430229297
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080fd00083023030f0c00c0c303cc00f1
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3c30fcc3cf0f3033cfb003f00ff03
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 430389297
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c40fd0f08c0c00c0c303cc0f0c
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3c30fcc3cf0f303c00fc030c0ff03
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 431829297
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030fc8c3ec00c0f100c0c3030300fd
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 431989297
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f103f43f23cc0c0c00c0c300cc0f0c
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f30c3c3cf0ff03c00fc03cc0f0c3
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 428957297
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3c300f103f4f3000c0c300cc0c0c
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f30c3c3cf0ff03c00fc03cc0f0c3
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 428805337
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc03303003000300f1
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 428813357
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc0303c4030303000d
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 431381357
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00ccf20034c323fc80310cc40cc00c0c0c0f300f1
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 430269357
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e000c00d00c0c0c03c4002
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 431709357
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c83f230f800d00c0c0c03c4032
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 431869357
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcc3f00cc3e3cfbf0300c80f10034c0c00c03303c30332
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 428837357
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330f800303c4030303000d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 428853357
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc0303c4030303000d
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 429509357
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e000c00d00c0c0c03c4002
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 429829357
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030008c3e03c4030303000d
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 430309357
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e000c00d00c0c0c03c4002
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 431589357
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0300c8c3e03c4030303000d
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 431749357
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c83f230f800d00c0c0c03c4032
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 431909357
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f30fc0330f8f3efc0c0f10034c0c00c03303c30032
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 428877357
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330f800303c4030303000d
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 428893357
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fd30f80f100c0c30303003d
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 431461357
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf13333ccc00c0c0cf030c31
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0c8c3ef0f8f3d30f7c3d0cf7f3d
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 1708933357
noncomputable def c568tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a5c0019702a9700065c02a6a004a090a9aca0d824aa6b2836092a9a8012824aa6ad836090002b60d8242a6ad836090000360d180000000006000001a0d180000a001a090002ca0d824
noncomputable def c568tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d52032eae4054c1abab9000106c1a5400041a328100000341a5405480cbab9aa5c0049702a974a0d5c02a5c0049702a97360d5c0aa5c6835700a97360d5c02a5d28357000000003281
noncomputable def c568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727755838912) c568tll c568tlr
noncomputable def c568trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a6a68352baa9a9a0d4ae2a6a00192b8002b60d48e000b283523aa9a80064ae000a000123805482506d54d520941b54054c1b06d50152092eae5354824bab94d5306c1b540029a0d48e
noncomputable def c568trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d520941cdd354800094b4d5306c1cdd35480d0737015306c1cdc05482507374d52000246ea9a80124ae01520000c0ea9aca0d4aeaa6ad8352b8a9aca0d4ae2a6a00492b805480d0737
noncomputable def c568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728724722862) c568trl c568trr
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328421714617) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1204a106c00684a0d6c1a68340030000), (unpackWindows 6 3 5 0x2a9a95354d5202a40028000), c568t⟩
theorem c568tll_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tll.values = true := by
  decide +kernel
theorem c568tlr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlr.values = true := by
  decide +kernel
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727755838912) c568tll c568tlr (by decide +kernel) c568tll_closed c568tlr_closed
theorem c568trl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trl.values = true := by
  decide +kernel
theorem c568trr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trr.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728724722862) c568trl c568trr (by decide +kernel) c568trl_closed c568trr_closed
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328421714617) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 8108933357
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e33fbc0303c43f100c00f0303003d
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 10668933357
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e33fbc0303c43f100c00f0303003d
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 11948933357
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0333f8003003c3f100f4c0c00c00f003c4c3e
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 14508933357
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4300c0cf303fcc033c3f3f0000c3f030003c3fff0
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfc3cfe3c00cf03f3fff4303e000f40f3d3c3f430fe
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 20908933357
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f10fc4f0c00c00f03030ccc
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcc3f0ffc0330f8f3e33fbf03
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 23468933357
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e33fbc0303c43f100c00f0303003d
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 24748933357
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe00f4c3e3cf8f0c03c40f000c033030303f1
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 428941357
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc0303c4030303003d
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 429269357
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030308c3e03c4030303003d
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 429429357
noncomputable def c578tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c7300c000c7003130033c00c000c0000cc0030300c
noncomputable def c578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xb003d300f7c03d003c700f1cc0c4f031fc0c4003d
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c578tll c578tlr
noncomputable def c578trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c20c30800c2c0308c0c2cc008f0023000bc0020c00bf002
noncomputable def c578trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c303e0c00f3003c00f8c03e3c30bf0c2000fbc03e
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c578t⟩
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  decide +kernel
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 429909357
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00c0f100f4c0c00c03303c300c2
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 430069357
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc33cf8cc230fbc030cf40f100f4f0c00c0c0c0cc40c2
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 430229357
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30cf3e0308c3ef00c03d0008f0c00c0c0c03c4302
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 430389357
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc33cfbc030c0c03d0308f0c00c0c0c03c4c3e
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 430709357
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e03c4030303003d
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 431029357
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e03c4030303003d
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 431829357
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3f230f803d00c0c0c03c40f2
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 431989357
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ffc3fc0cf3ef00fcc303c80f100f4c0c00c03303c30c3e
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 428957357
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcc33cfbc03fc0c0f100f4c0c00c03303c30c3e
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 429445377
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e000cc0303c400200c000c303003e
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 429765377
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f8c3e300c0f100c000c3030002
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 429957377
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc3e300803e000c0f10034c0c00c000c00c4002
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 429973377
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03300803e30f80f10034c0c00c000c00c4002
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 429997377
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc3e300803e000c0f10034c0c00c000c00c4002
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 430061377
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03300803e30f80f100f4c0c00c000c00c4002
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 430069377
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x230080f100f433d3c3003100c000c3030331
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc033c0ff0330f8f3e0308cc200f8c03
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 430077377
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f100f40023030f0c00c03300030031
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03030cc0300f8c3e3cfbc03
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 430245377
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e000cc0303c400200c000c303003e
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 430613377
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3030f0c03c4f3000c0c300cc000c
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cf03fc0cc0300f8c3e3cfbc03
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 430637377
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c300f1033400c00c0c303cc0c0c
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cf03fc0fc0330f8f3e300c303
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 430709377
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd00c8f0c33300f10030c0c00c0c303cc030c
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc33cf8c0300f8c3e0cfbc03
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 430717377
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8f0c03c40fd3cc000c00c0c300cc0c0c
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0fcc30f0fc0330f8f3e300cf03
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 1711365377
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0300f133c400c00c303003c0c0c
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03f00fc3e00c803e30f8cfe
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 2991365377
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaba436e6d900008758e0800058e328100010dbad3000000032812ae80439b64aba01198342ae90de60d00028008b2c000000006000003ac7180000b986ecb0000010eb4c
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9800875b0027986dd6c055a1d6a1f0157bcc374805580004030157b75a87d7468008cba5d1b986f2e80000116996000a0001638002bac758e00010dda658055a330dd2
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115172226) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcc370de408cedd643adbcc1198436e021c0021d638000), (unpackWindows 4 3 5 0x2ae802ac0028000), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115172226) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 8111365377
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03ccfe00f8c3e300c0f10fc400c00c00f03030032
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 10671365377
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03ccfe00f8c3e300c0f10fc400c00c00f03030032
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 11951365377
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc0333f8003f00c03e0fc4032303003003c000c03c4c3e
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 15791365377
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1568dbadd0000010eb4c0000e73ad30002edceb642aea046e0d0abab9db834000000006000003ac7180000a0022cb0abaeddb834
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bac758e00008758e0800039d6382000a0001638abab9ce6d90000000ca0400058e32812aea0439b64abaedce6d9
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23013550964) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156000100d756bb6edba01568dc3b58055bb70ed65d5ae73b6e9756edcedba0000e75a658002edd6cae5d5a00236e9756a36edba
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5cbb6e75b0026e739d6c009edce75b01728db9d6cabeeddb7430156e75aa7cabe811b7432afae76dd0c009800875b
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22986713759) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1141142) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6ddb73b6046dceb21d676dc8dbb6e739ce021c0021d638000), (unpackWindows 4 3 5 0x2aea02ac0028000), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23013550964) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22986713759) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1141142) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 17071365377
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330f0cfc30ccc3033c0c00c00f0003030c
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3efccbcf2ffc8032ff300f10fc7c32
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cffefff8c03fcf8cfef0f833e3cfbcfe
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fcfc3fc0ccc3f30ffc3
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 18351365377
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f300fc03f0f803e30f8cfe0fc7c0c03c400c00c00f03030032
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 20911365377
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3200f8ccc03c43f1303030c00c00f00030f0c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfff03330fcc3300fc030cf8f3e33f8f03
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 23471365377
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0fccfe00f8c3e300c0f10fc400c00c00f03030032
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 24751365377
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f8ffe30f803200f8f3e03c4c0c3c300f000c033000303f1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3c3ff0ff03f00cf03f30fc3f
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 431525377
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f8c3e300c0f100c000c3030032
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 431685377
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c3f200f8c3e03c403200c000c30300f2
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 431845377
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03030fc033cf8c033c0c03e03c403230300300cc000c3c30c3e
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 1708805397
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c00f03c40303030c3e
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 2988965397
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c00c30303030031
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fc033008c3ef0f800f
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 2989125397
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cc0230fbc03c0c40f100c0c0c00c70f1
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 2989285397
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3008c3ef00f0f1000803100c0c0c03c7002
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 2989765397
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3e000fc0300c40f100c000c3030c02
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 2990085397
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c00f30f8003300c0f13008c0c00c000c00c403e
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 2990245397
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3ef00c0f100c0c0c00c4c02
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 2990725397
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303fc03f0c8c3e003f0f1f0c40f100c40303033c0cc0c4c32
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 2990885397
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0ff00fc3230f800fc3c703103c7c0c00c0c0c00c4c32
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 2991045397
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3ef00c0f100c0c0c00c4c32
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 2991365397
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc833103c4c3203303cc00c0c0c3c30031
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0fcc3ff0fc033fc8c3e3cf8303
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 2991685397
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cc0ff00c0fec3f800f30c80f1c3c403100c0c0cc0c4c3e
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 4268965397
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030002
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 4269125397
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3008c3ef00c0f1c3c403100c0c0cc0c4002
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 4269285397
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030002
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 4269445397
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c00200c0c0c03c4c3e
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 4269765397
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030002
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 4270085397
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030002
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 4270245397
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c00200c0c0c03c4c3e
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 4270725397
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303fc03f0c8c3e003c03203c70f130c40303033c0cf0c7032
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 4270885397
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0ff00fc3230f800fc0cb0f100cbc0c00c0c0c03c4c32
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 4271045397
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003300fc0303c403200c000c3030c3e
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 4271525397
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030032
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 4271685397
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc8c3ef00c03200c0c0c03c40f2
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 4271845397
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c00ffc0cf3ef00c0c30cc80f100c8c0c00c03303c30c3e
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 5548805397
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf000fc0303c40303030c3e
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 8108805397
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c00f03c40303030c3e
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 9389125397
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c43031cc0c4f031000c4c031000c0300ccc033c031
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3c00c000f3003ff0020c00b30023c008303e
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 9389285397
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4f0310c0c73031fc0c70031300c7300c000c0300c000c7c031
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c000f0c0f8f003c003f30023c00bc002c0008c0020c00bf002
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 9389765397
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3e000fc0300c40f100c000c3030c02
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 9390085397
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c00f30f8003300c0f13008c0c00c000c00c403e
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 9390245397
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3ef00c0f100c0c0c00c4c02
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 9390725397
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030003c3032fc0c8303e3c0c7f031000c0300c000c400f1
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 9390885397
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0320c0f8f003003c43032000c0300c000c4f032
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 9391045397
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3ef00c0f100c0c0c00c4c32
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 9391365397
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc0fcc3f00cc3e3cf830330c803103c4f0c00c0c0c0330f32
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 9391845397
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3fc033fc8c3e003c0f130c803100c0c0c0cc4cf2
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 10668965397
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030002
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 10669125397
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03cc3ec008c02f00c0f1c3c403100c0c0cc0c4002
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 10669285397
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030002
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 10669445397
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c00200c0c0c03c4c3e
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 10669765397
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030002
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 10670085397
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030002
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 10670245397
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c00200c0c0c03c4c3e
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 10670725397
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c40f100cbc0c00c000c3030c31
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0330fbc3e000fc03
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 10670885397
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230cbc0c00c000c30300f1
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0330fbc3e000fc03
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 10671045397
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003300fc0303c403200c000c3030c3e
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 10671365397
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03cc3e33fbc0303c43f100c00f03030032
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 10671525397
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40303030032
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 10671685397
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc8c3ef00c03200c0c0c03c40f2
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 10671845397
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3003ff033cfbc03030c0f100c8c0c00c03303c30c3e
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 11948805397
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf000fc0303c40303030c3e
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 15788965397
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc3ef008c3ef00ccf1f0c40f1f030030c0c0c0c30c7cf1
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 15789125397
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff03f30ffc03f008c3e00ff0f1f0c40f1c0c40303033c0c30c4c02
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 15789285397
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff03f30ffc03f008c3e00fc00203c70f130c40303033c0cf0c7002
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 15789765397
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ef00c0f100c0c0c30c7c02
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 15790085397
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ef00c0f100c0c0c30c7c02
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 15790245397
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc0300ffc3103c7c0c00c0c0c30c7c02
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 15790725397
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc0300ffc3103c7c0c00c0c0c30c7c32
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 15790885397
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc0300ffc3103c7c0c00c0c0c30c7c32
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 15791045397
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc0300ffc3103c7c0c00c0c0c30c7c32
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 15791365397
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf13333ccc00c0c0cf030c31
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f30fbc3ef00cc3f
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 15791685397
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff00ccfef3f803ff0cbc3103c7c0c00c0c0c30c4c3e
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 17068965397
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff0fbc0230fbc03f3c40f133c4c0c00c3030f030c02
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 17069125397
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc3ef00c03f03c70f100c0c0cc0c4c02
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 17069285397
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcc0230fbc03c3c400200c0c0c03c7002
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 17069765397
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f8003f00c0f100c000c3030c02
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 17070085397
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0300fcc3e000cc0303c4c0200c000c303003e
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 17070245397
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30fbc0303c40303030c02
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
