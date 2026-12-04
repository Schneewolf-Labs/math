import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c733M : Machine 4 := unpackMachine4 4263845597
noncomputable def c733tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ae607522b000652348ac9ad807522b0a9981d48ac62e607522b000601d48ac2a5807522b000281d48a4000000006000005234180000b48d22918b601d48ac
noncomputable def c733tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b16003a745335800e9d100011a0ca040c5800e9d14b16003a7466b9d2348ac01520000a04a99d2348ac62d948d22b26b652348ac62e748d22b00000003281
noncomputable def c733tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727546284204) c733tlll c733tllr
noncomputable def c733tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cd71a46745735c6919d103171a467452c5c6919d15b171a46745335ba919d15cd6ea467452c5ba919d10152ea467440c5ba919d15b16ea46744054c6919d1
noncomputable def c733tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18b601d45c69ad8075171a6b9800073a00180751718a9601d45c662d80001cea6b6000073a000a0001238002d23448e2a580001c698b9800073a
noncomputable def c733tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520562434) c733tlrl c733tlrr
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909321681) c733tll c733tlr
noncomputable def c733trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xea4585c000469161762e748d171a6b9d2345c60152001985d8b652345c69ad948d171800652345c662e6075171a6b981d45c62a5948d1718a99d2345c6
noncomputable def c733trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16c5ba91a334cd6ea468cc054ba91a330316ea468cd2c5ba91a334cd6003a8cd735800ea330316003a8cd2c5800ea335b16003a8cc0003a91a33
noncomputable def c733trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682855987) c733trll c733trlr
noncomputable def c733trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cd6003993d735800e64f0316003993d2c5800e64f5b16003993d6c5c691a334cd71a468cc0c5c691a3300011a468cc054c691a334b171a468cd735c691a33
noncomputable def c733trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1335c69164f5cd71a4593c0c5c69164f4b171a4593d6c5c69164f4cd6ea4593d735ba9164f0316ea4593d2c5ba9164f5b16ea4593c054c69164f
noncomputable def c733trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22744208975) c733trrl c733trrr
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594970675763) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728401528262) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x291a01d48d22ea440070000), (unpackWindows 15 3 5 0x135cd8b995339ad8c5b0a96000c5cd699ad6c5a58b031602a40028000), c733t⟩
theorem c733tlll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlll.values = true := by
  decide +kernel
theorem c733tllr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tllr.values = true := by
  decide +kernel
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727546284204) c733tlll c733tllr (by decide +kernel) c733tlll_closed c733tllr_closed
theorem c733tlrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrl.values = true := by
  decide +kernel
theorem c733tlrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlrr.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520562434) c733tlrl c733tlrr (by decide +kernel) c733tlrl_closed c733tlrr_closed
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909321681) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trll.values = true := by
  decide +kernel
theorem c733trlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trlr.values = true := by
  decide +kernel
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682855987) c733trll c733trlr (by decide +kernel) c733trll_closed c733trlr_closed
theorem c733trrl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrl.values = true := by
  decide +kernel
theorem c733trrr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trrr.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22744208975) c733trrl c733trrr (by decide +kernel) c733trrl_closed c733trrr_closed
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594970675763) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728401528262) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 4583997217
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00803e33f7cfdc0080f1c3c4c3100c3c30f0c4c3d
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3cc0ff03cc3303fb0fef0cc0cf
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 4903845237
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4cccf3300cc00c000cc0330cc
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303cc3ec3c7002f008c33
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 4903845277
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4ccc00c00ccc333ccc
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303cc3ef00803ec0f8c33
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 4903845337
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0080f1f3c7c313333cccfcc7f0c0c30f0c30300300cc000cf0300cc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fc0f3c3ff33f0ccf33303ff3ef0f8f3ef30b302fc0b0c230f8c33
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 4903845377
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1f000800f10c3c4f0f1fc330f031000c030cc3c333f031
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03ff33e3c0cff03300cf8333e0c0f8f03efc0f8f33e
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 4903845477
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30ccc3ef0fbc33c00bc3103c4cfc00c00fcf3f3c02
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 4903845497
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc33f008c3ef0cfc3103c4cfc00c00fcf3f3002
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 5031853217
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002f3c4c0df0340f100c3030f0c4cf1
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30cfc33303ccfe30fbc3e03fbcfe
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 5095845217
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec00bc0200f80f100c0c31f0c70f1
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc0f30cfc33303c0cf
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 5543909217
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x302f337c020334cf1f3c4ccdfcc7f30f0c7c3000c0c303cc00f1
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303f303c30fc0f000cf3efcfbc3ef308c3e0cfb003
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 5543917217
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f02f337c0203340f1f3c4ccdf0c4f30fcc3c3000c0c300cc3f31
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03f0c3303c30fcc0f0030c0cf3e30fbc3efcf80c3
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 5543989217
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7f3103c7cf13cc3f3000c0c30f0c3c31
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2fff7c02fc0bcfdfcf40fd33f4ffd
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ff8f3eff08c3ef0fbf3e
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3f0c3c00c303cc0f3c3
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 5543997217
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf00f3c000f0000fc0033c03c30fdfc008f031000c0f030003c4303e
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 5863909217
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc03cf0cf3c033f00fcc030f0000c330300ccc330f0
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cd0333403cd30f34c0cdcffc0f031003c7c0cd
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff023cc080f020fc08030233f37cfcdfc0083302
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f33cccf00f0303cc333f00cc0c3300ccc0f33
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xf0fc300), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 5863981217
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7c3d3fc7ff103f70f10fc7c3100c0c3003c73f1
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fffef3f8ffec0cfc0230f8ffd0ff73fdfff4cfe
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 6183909217
noncomputable def c749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7c31fcc40f1f3c0ff000c00f033c3ff0
noncomputable def c749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0083cd3f37fcdf037f0d0fc4ff1ffc7ccd
noncomputable def c749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c749tll c749tlr
noncomputable def c749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8f3efcf8cfe30fbc3efc0bcc2ff0833e
noncomputable def c749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0fcccf0f3fff8033c0cf3f3
noncomputable def c749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c749trl c749trr
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749tll_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tll.values = true := by
  decide +kernel
theorem c749tlr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tlr.values = true := by
  decide +kernel
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c749tll c749tlr (by decide +kernel) c749tll_closed c749tlr_closed
theorem c749trl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trl.values = true := by
  decide +kernel
theorem c749trr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trr.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c749trl c749trr (by decide +kernel) c749trl_closed c749trr_closed
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 6183917217
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff0f0c7f31f3c03f000c00f033c0ff0
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08fcdff37c02fc37ccd0fc7ff1f0343cd
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffe3cfbf3eff08c3ef0f8cfe
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0fcf3f3cccc0f3c3ccc0f
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 6183989217
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f1f3c0ff000c00f033c3ff0
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08ffdfff7c0233f7cfdffc7c3dfcf43fd
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c751tll c751tlr
noncomputable def c751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8cfef3f83fef0f8f3e0f0bfc230fbf3e
noncomputable def c751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3f0f3c0cc333cccf3f3
noncomputable def c751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c751trl c751trr
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751trl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trl.values = true := by
  decide +kernel
theorem c751trr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trr.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c751trl c751trr (by decide +kernel) c751trl_closed c751trr_closed
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 6183997217
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc7c3f100fc400f1c03c703f1fc3c3c0f03c3c300f0000c000f0303c0f031
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fecc3fbf0023cff7f3fd0c0fbf03d0cff7f3f1ccfc4f3f13c0f733fd
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c752tll c752tlr
noncomputable def c752trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33c00cf3c03ff00fc033c000f3003f0033fc3f80033f00cfc00f
noncomputable def c752trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c3fcf33f3fcfcfcff3fc3cf03f3f03cffc33c03cf30f3f0fcf
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trl.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trr.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 6311845217
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e0330833c203f0bf002000c0f031003c4f0c2
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f03fccf00f0cc3cccf300ccc0f33303cc03f3
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 7719845237
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30fbcf1f00bc3e03c7c0cf0c400c00c30303030cf1
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 7783845277
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4c0c00c30300033c0c
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f300fc03303fc3ec00bc0230f8003
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 7911845277
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f000fc0230f8c03000bc3103c4c0c00c000cf033002
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 7975845277
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2f0c40f1c3c4c0c00c000cc033c0c
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303f003f008c3e000cc03
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 8103845277
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f000fc0230f8c03000bc3103c4c0c00c000cf033002
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 8231845277
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002f0c40f1000bc0c00c000c3030c31
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303c00300f8c3ef0f8c03
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 8295845277
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc0330f8003f00f00203c4002f0300300030c0cf0c7c02
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 8487845277
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303c033f008c3e30cc002f0c40f1f0300300030c0c30c7002
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 8551845277
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f1000bc0c00c000c3033c31
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc33f008c3e00cfc33
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 8615845277
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0f00cfc0230f8c33000bc3103c4c0c00c000cf033002
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 8935845277
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c400f13cc33f30c3c0c7f00c00c30300c000c003303c030330c
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3308ccc200308c0c2f0308c002f0008fcf1fc3c40cf1ff3c7f002
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcccc0cf300ccc33333cccc30333c0cc333e0c0fbf03efccfbf033
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccfff33ff0cf0333c3ccf0033c30cf03fccf00ffc03cf0cf
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249026) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249026) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 7783845297
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000fc0230fb00303c7c0cf0c700c00c000c30330f1
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 7847845297
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f1c03c4c0f1fc0c700313c0c400f13c030300ccc030c030000c30030f00c3f00c
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00fc003cf00ff000ff03e3000c000fcc0fbf0020c0fbf0f1cc3c4f0f10c008f03e
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 7911845297
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc00cc0f30f8002f00800303c7c0cf0c700c00c000c30330f1
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 7975845297
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000fc0230fb00303c7c0cf0c700c00c000c30330f1
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 8167845297
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c003f008c3ec00c0f130c7c31f0300300030c0c00c4c02
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 8231845297
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f000fc0230fb003000bc3103c4c0c00c000cf030c02
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 8295845297
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc03f00bc3103c4c0c00c000cf030c3e
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 8487845297
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0ccc0f30fb0f1f008033f0c7c0c30c700c00c000c30300f1
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 8615845297
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303f03330f803330cf0f1f0c40f13030030003300cf033c02
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 8807845297
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0ccc0ff0fbc0230f803333c7c3103c4c0c00c000cf033cf1
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 8871845297
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bf02f3c7c02030bc31fcc4c0c00c000cf0300f1
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3f0330ccff3ef0f8f3e00cf333
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 7719845337
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0230f8c0ff033c3100c000c30300f1
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 7783845377
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f000cc0f30fbc0200fbc3e03c4c31f0c4c0c00c000cf030002
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 7847845377
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230c7c3103c7c0c00c000c3030031
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc3ef00803e30f8003
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 7911845377
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f000cc0f30fbc0200fbc3e03c4c31f0c4c0c00c000cf030002
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 7975845377
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f000cc0f30fbc0200fbc3e03c4c31f0c4c0c00c000cf030002
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 8103845377
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f000cc0f30fbc0200fbc3e03c4c31f0c4c0c00c000cf030002
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 8167845377
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230c7c3103c7c0c00c000c3030031
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc3ef00803e30f8003
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 8231845377
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f000cc0f30fbc0200fbc3e03c4c31f0c4c0c00c000cf030002
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 8295845377
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f000cc0f30fbc0200fbc3e03c4c31f0c4c0c00c000cf030002
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 8487845377
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f00ccc0f30fbc0200fbc3e03c4c31f0c4c0c00c000cf030002
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 8551845377
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xbc3103c7c0c00c000c3030c31
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc3ef00803e30f8033
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 8615845377
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xbc3103c7c0c00c000c3030c31
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303c03300f8c3ef0f8c33
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 8807845377
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f00ccc0f30fbc0200fbc3e03c4c31f0c4c0c00c000cf030002
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 8871845377
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02fc0bcf1fcc40f10008c31f0c4c0c00c000cf030f31
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f0cccc0ff03cf3efcf8c3ef30803ef0f8033
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 8935845377
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xbc3103c7c0c00c000c3030c31
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f3303c03300f8c3ef0f80f3
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 7719845397
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03c303e0003c00f1000c0300c3c0c7f002
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 7719909437
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c7f0f1fc0c400f10c3c4f03cfc0f3f030000c0f0300c0f0f031
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03ff00f0ccf8f33efccf8f03efc0fbf0023c337f0cd0c0f8033e
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 7719917437
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c430cd3c0c4fc313ccc4f3300c0f00c30000c0f0303f0c03c3c
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3c3c3e3c03cfc0ffc30bfcc2fc00bfc02fcc08303e
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 7719989437
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff0020c0f803fe3c0c400f1000c0f0300c0f030fd
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 7719845457
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0f1f008c3ef0f0c3100c003c30f3c31
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 7719845477
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff008c3e003fc3103c4c3c00c003cf0f0c02
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 7783845497
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fc3ef008c3e300ccf1f0c40f130f0030c0c003cf0f3cf1
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 7911845497
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc03f008c3ef00fc3103c4c3c00c003cf0f3002
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 7975845497
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303f00330f8003300f0f1f0c40f130f003000f303cf0f3c02
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 8103845497
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8c03f00fc3103c4c3c00c003cf0f3c02
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 8231845497
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0ff0f803e30f8c0303c4c31f0c4c3c00c003cf0f3c02
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 8295845497
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0330f8c03003fc3103c4c3c00c003cf0f3c02
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 8487845497
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8c33f0cfc3103c4c3c00c003cf0f3c02
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 8551845497
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8c33f0cfc3103c4c3c00c003cf0f3c02
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 8615845497
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8c33f0cfc3103c4c3c00c003cf0f3c02
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 8743845497
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0f30f80f1f008c33f3f00fc33f0c3c00c003cf0f3c31
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 7719877537
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1003f0f031003c403f0000c030303c0c0303c
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f0003cc00ff003c303e0c334f0cdfc00833fe
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 7719909537
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1f0c40f13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffff8c0ff3fbf3e33f8ffef0fbc0230fbccdffc7c0dff34f3e
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 7719917537
noncomputable def c809tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f00fc33f003c00c00f00fc0c3c
noncomputable def c809tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f313ff3ffcf0c40f1
noncomputable def c809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c809tll c809tlr
noncomputable def c809trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3eff08c3ef0fbf02f337fcdf00bcc2
noncomputable def c809trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3fffe33fbcfe3ff8c0f
noncomputable def c809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c809trl c809trr
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tll_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tll.values = true := by
  decide +kernel
theorem c809tlr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tlr.values = true := by
  decide +kernel
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c809tll c809tlr (by decide +kernel) c809tll_closed c809tlr_closed
theorem c809trl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809trl.values = true := by
  decide +kernel
theorem c809trr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809trr.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c809trl c809trr (by decide +kernel) c809trl_closed c809trr_closed
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 7719957537
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0c3f0fc3c3ccf0ff3c0c0f0f03c000c003f003fc03c3c
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd3fff40ff13c3f4fcfd3ccc4ff3100ff0f0313f0c400f1
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe0fffbffc20c0f83c3efc30bfcc2ff00bf302ffc0bf3c2
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cffff3fff0ffc33ffccf3cc3ff30ffc03cfc0fff03cff0f
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 7719989537
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcf0c43fc33f3cfc3ff0c3cf0f03f000c00f000f00fc
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3f8ffefffbc0230fbcfd0fc7c3dfff4cfe
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 7719997537
noncomputable def c812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f033c3cf3f3c00f0c3c00c00f00fc3c3c
noncomputable def c812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c812tll c812tlr
noncomputable def c812trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33f8c3ef0f8f3efc0bcc2f3f7ffdf00bfc2
noncomputable def c812trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3ffbffe303ff0f
noncomputable def c812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c812trl c812trr
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tll_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tll.values = true := by
  decide +kernel
theorem c812tlr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tlr.values = true := by
  decide +kernel
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c812tll c812tlr (by decide +kernel) c812tll_closed c812tlr_closed
theorem c812trl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812trl.values = true := by
  decide +kernel
theorem c812trr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812trr.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c812trl c812trr (by decide +kernel) c812trl_closed c812trr_closed
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 7719853577
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c7f0f1fc0c400f10c3c4f03cfc0f3c030000c0c0300c0f0f031
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03ff00f0c3f8f0fefc3f8f03efc0fbf0023c037f00d0c0f800fe
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 7719861577
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d3c0c400f1000340031000c030300c0f0c031
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03c000f3003c303e0c00b3002fc00800fe
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 7719901577
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03c303e0c00bf002003f800f1000340031000c0303c3c0c4300d
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 7719917577
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c303e003f8000f003c4300d000c0303c3c0c7f002
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 7719933577
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03dfc0f4f031003c4303d0c0f0f03c000c0f030fc0c3f03c
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf0fefc3f8f00f0c0f800fe3c3f7f0fdfc00830fe
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 7719941577
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ffc008303e003f800f1000c0303c3c0c4303d
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 7719981577
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f403fd3c0f400fd0c3f403f103fc4f031000c0303c003c4303d
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe3c03c00fe0c3f833fe3fff7f0023cff40ffd0fff4303e
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 7719989577
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ffc008303e003f800f1000c0303c3c0c4303d
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 7719997577
noncomputable def c821tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc72093ab10002d976aa42a72093ab1000280ceaa4000000006000003976180000165d8600002b976aa4
noncomputable def c821tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8e62001b2e40002ec32814e62001b2e40548000281cc72e5dab10a9cd976ac4cc7365dab100000003281
noncomputable def c821tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729265171140) c821tlll c821tllr
noncomputable def c821tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b65d9754a96b9765d5cc5ae5d9757316824e5d58e62004b2e400680ce5d52a5a0939754006b9765d5
noncomputable def c821tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x152bb2f365398c9cbcd98e63272f36639899cbcd9cc5b65d975405499cbcd94e62672f364054c9cbcd9
noncomputable def c821tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727688111573) c821tlrl c821tlrr
noncomputable def c821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346606542009) c821tll c821tlr
noncomputable def c821trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc72000246800019d56960000bb55a58002b97648e8e62bb2f364a928000302000a0001238002d97648e
noncomputable def c821trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc720002528a9cd9768aecc7365da2b8a9cb9768aecc72033a2b8a9c824e8aecc72093a2bb31cb9768ae
noncomputable def c821trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729205762222) c821trll c821trlr
noncomputable def c821trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8e620049d9e398aecbb374e620049d9c054aecbb378e63272ecdc0002ecbb374e62bb2ecdc054c9cbb3701520019c5c00019cbb374e62bb55b99398c9d56e68e632755b98054aed56e68e62bb55b99398c9cbb37
noncomputable def c821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22760216294) c821trl c821trr
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346655534297) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2cbb3976002409380672ecb9396672c0030000), (unpackWindows 7 3 5 0x198e4a9cc7314e6202a40028000), c821t⟩
theorem c821tlll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlll.values = true := by
  decide +kernel
theorem c821tllr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tllr.values = true := by
  decide +kernel
theorem c821tll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729265171140) c821tlll c821tllr (by decide +kernel) c821tlll_closed c821tllr_closed
theorem c821tlrl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlrl.values = true := by
  decide +kernel
theorem c821tlrr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlrr.values = true := by
  decide +kernel
theorem c821tlr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727688111573) c821tlrl c821tlrr (by decide +kernel) c821tlrl_closed c821tlrr_closed
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346606542009) c821tll c821tlr (by decide +kernel) c821tll_closed c821tlr_closed
theorem c821trll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trll.values = true := by
  decide +kernel
theorem c821trlr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trlr.values = true := by
  decide +kernel
theorem c821trl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729205762222) c821trll c821trlr (by decide +kernel) c821trll_closed c821trlr_closed
theorem c821trr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trr.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22760216294) c821trl c821trr (by decide +kernel) c821trl_closed c821trr_closed
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346655534297) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 7719845597
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001160ca04a99b22c8ac9ae6c8b22b00548000281000ac8b2290a9981cc8ac00000000600000322c180000a03322926b981cc8ac
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54c5919b14cd716466c4054b9919b14cd6e6466c5735b9919b1015266466c533599919b15cd6001a6c5335800e9b15cd6003a6c573599919b1
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320031381937) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa99b22c5c69ae6c8b171a6b980cc5c62a66073171a6b981cc5c69ae60001c6a6b9800073a2a4a0000c08002800048e000ac8b1238a9980cc5c6
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cd7164593d735b99164f0153164593d335c59164f5cd6003993c054b99164f0000664585c00045916174cd6003993d335b99164f
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682822167) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594982209969) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x459173226644007322c039803300030000), (unpackWindows 7 3 5 0x135cca99ae6b4cd602a40028000), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320031381937) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682822167) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594982209969) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 9383909217
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f000cc0f30fbc0200fbc3ef03400d3037c3100c0c3103c4002
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 10023909217
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d0fc400d3037c3100c00f030c40f1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c033303fc3ef00803e30f8cfe
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 8999917217
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff0020c0f8000f003c4300d000c000313c0c43002
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 8999989217
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03c303e003f8303d000c0f031003c7f002
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 8999997217
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0020f0083c3d003c4303d0c008fc3100cc4f031000c00031030c4f331
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30f0033cfc0f3c03c0c0f00c3c303e0f0f830c20cc0bf302fc308000f
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 10279845217
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3ef0f8c0f03c7c0200c0c31f0c403e
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 11943845217
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303fc0200c3c3103c4c3e
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 12007845217
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e000c00f03c4c0200c0031f0c7c02
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 12263893217
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02fc080f1f3c40cd3cc3c3100c0c300cc3f31
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ffcf803330fbc3e3cf800f
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 12583853217
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c7c3100c303003c00f1
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfef008c3ef0f8033
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 12583901217
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30343f10037c3100c00f000c40f1
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfe300bc0230f8033
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 12583909217
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc3e33f800ff0083f1f037c3100c00f003c4c3e
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 12583917217
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03330f8cfe003c3f1f037c3100c00f003c7c02
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 12583941217
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03330f8cfe003c3f1f0f7c3100c00f003c7c02
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 12583949217
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03330f8cfe003c3f1f0f7c3100c00f003c7c02
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 12583981217
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c00f0f0c43f1
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303ccfefff7c0230f8ffe
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 12583989217
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cccfef3f800ff0083f1f0f7c3100c00f003c4c3e
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 12583997217
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc230fbc02f0f7f3dfc080f1f3c7c3100c00f0fcc43f1
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0c3cf0ffc3c00f303ccfe3cfbf3e00cfc0f
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 12647845217
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303fc0200c3c3103c4c3e
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 12711845217
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf02030bcc203c7cf100c3c31fcc7c02
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3c3333cfbf3e00cc00f
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 14119893397
noncomputable def c843tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b45d1720a96d1745c8000a08d2490a9782349247a5e08d2490002d1749242a5f45d2490a9680008980000000060000051741807a5a0002261e97d174924
noncomputable def c843tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11a2e8d4054c68ba350000ba2e8d4054ae8ba354bd2ba2e8d52f480002810000000ca05e9682345c8001a08d1720a9682345c801520000a040002e83281
noncomputable def c843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102069249480) c843tll c843tlr
noncomputable def c843trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb45d1238a97d1744ae2a4a0000c09e928000302000a0001238054c68b7d14bd31a2df44054ae8b7d1015200468d52f48011a354bd2ba2df452f480117d1
noncomputable def c843trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54c6926bf4bd31a49afc00046926970152ba49afd2f4ae926bf01520019a5d2f480066972a5e08d12b9e9782344ae7a5e00013180002e92697
noncomputable def c843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102337684654) c843trl c843trr
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302657022517) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x11a517400231a2d7458000), (unpackWindows 6 3 5 0x1e97952f4bd202a40028000), c843t⟩
theorem c843tll_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tll.values = true := by
  decide +kernel
theorem c843tlr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tlr.values = true := by
  decide +kernel
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102069249480) c843tll c843tlr (by decide +kernel) c843tll_closed c843tlr_closed
theorem c843trl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trl.values = true := by
  decide +kernel
theorem c843trr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trr.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102337684654) c843trl c843trr (by decide +kernel) c843trl_closed c843trr_closed
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302657022517) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 14119893597
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fff0020c0f8f03f3c0c400f1000c3f0300ccf0f0cd
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 14119909217
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fff3e30fc33e30fbc3e3cfbccdf3c4ccd03c4030f0c3c3133c7c02
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 14503917217
noncomputable def c846tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ff0ffc0cf000c3c30fcc3cf0
noncomputable def c846tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337c0d03c7cf1ffc7f0d
noncomputable def c846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c846tll c846tlr
noncomputable def c846trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcc2ff37c02fc0bfc2
noncomputable def c846trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3fbffe0c0fc3f
noncomputable def c846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c846trl c846trr
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tll_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tll.values = true := by
  decide +kernel
theorem c846tlr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tlr.values = true := by
  decide +kernel
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c846tll c846tlr (by decide +kernel) c846tll_closed c846tlr_closed
theorem c846trl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846trl.values = true := by
  decide +kernel
theorem c846trr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846trr.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c846trl c846trr (by decide +kernel) c846trl_closed c846trr_closed
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 15143917217
noncomputable def c847tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c847tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdfc34ccdf337ff103c7cf10fc7c0d
noncomputable def c847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c847tll c847tlr
noncomputable def c847trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbcc2ff37c02fc0bfc2
noncomputable def c847trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc333f3f8ffefff8c3f
noncomputable def c847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c847trl c847trr
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847tll_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tll.values = true := by
  decide +kernel
theorem c847tlr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tlr.values = true := by
  decide +kernel
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c847tll c847tlr (by decide +kernel) c847tll_closed c847tlr_closed
theorem c847trl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847trl.values = true := by
  decide +kernel
theorem c847trr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847trr.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c847trl c847trr (by decide +kernel) c847trl_closed c847trr_closed
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 15335917217
noncomputable def c848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f313fc3ff0f0c4cf000c3c30fcc3cf0
noncomputable def c848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f37f0df3c7ff1f034ccd
noncomputable def c848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c848tll c848tlr
noncomputable def c848trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0f8f3efcfbfc2f00bf02f308c3e
noncomputable def c848trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ccc0f30fcfc3f
noncomputable def c848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c848trl c848trr
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848tll_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tll.values = true := by
  decide +kernel
theorem c848tlr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tlr.values = true := by
  decide +kernel
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c848tll c848tlr (by decide +kernel) c848tll_closed c848tlr_closed
theorem c848trl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848trl.values = true := by
  decide +kernel
theorem c848trr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848trr.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c848trl c848trr (by decide +kernel) c848trl_closed c848trr_closed
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 14119973377
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0f4f3f1fcfc7f0f1003c4f0f10cfc4f0313cf33f3ccfc3300030fc0c0f0cc0cf33f031
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03ffc3f8f03fffcf83f3e3fcf8f0fefccf8333e3ccf8303efc3f7f002fc0f80f3e
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 14119973397
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc43fcc3c0c400f103fc03ff0000c3f0300cfc033cc
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0cff83ffe3c0fff0023cff40ffd3fff4303e
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 14119973597
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffff0020c0f8f03f3c0c400f1000c3f0300cff0f0fd
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 14119989217
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcffe30f83fefff8cfdf3f7c3100c3c3003c7c02
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 14119997237
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c4ccc00c3c30c033ccc
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3ff008c3e30fc3ff
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 14119997277
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c7ccc00c3c303330c31
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3ff00b03e30fbc3f
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 14119997337
noncomputable def c855tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c855tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c7f31f330fccff300f1
noncomputable def c855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c855tll c855tlr
noncomputable def c855trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbfc230fbc3ef00bf02f3f4ffdfff7cc2
noncomputable def c855trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3ffff8c3ff0fccff
noncomputable def c855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c855trl c855trr
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tll_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tll.values = true := by
  decide +kernel
theorem c855tlr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tlr.values = true := by
  decide +kernel
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c855tll c855tlr (by decide +kernel) c855tll_closed c855tlr_closed
theorem c855trl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855trl.values = true := by
  decide +kernel
theorem c855trr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855trr.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c855trl c855trr (by decide +kernel) c855trl_closed c855trr_closed
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 14119997377
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdf333c3100c3c3033300f1
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f0ffcfff3cfbf3e30fbc3e0cf8c3f
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 14119997437
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ff008c3ef0fccfdf0c40f133f0030f0c3c3cf3f3cfd
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 14119997457
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff008c3e30fccff
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
