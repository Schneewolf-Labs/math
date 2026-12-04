import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c732M : Machine 4 := unpackMachine4 734623277
noncomputable def c732tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0cc3c0f330cfcc0ff30cf0c0fc30000c330303c0c33330
noncomputable def c732tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf030fff00c033300cccfc0f3f00f3c33cf03f3c33ff0
noncomputable def c732tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c732tlll c732tllr
noncomputable def c732tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff303ccccf33333cccfc3030cc0cc33330c0fc3330cc
noncomputable def c732tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c373f31003c4030dcccc40f310f0c73c310ccc43f31
noncomputable def c732tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c732tlrl c732tlrr
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c732tll c732tlr
noncomputable def c732trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf373ccd00f34c3cdcc334cccd33c34c0cd0c3343ccd
noncomputable def c732trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c800f2303c80cf2330c8c3320ff373fcd300c8cf32
noncomputable def c732trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c732trll c732trlr
noncomputable def c732trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333800ce303380cce33038c30e30fc8cff230038cf0e
noncomputable def c732trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccc3333ccccc3f330f0cf3c3333f383033cc0cc0333
noncomputable def c732trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c732trrl c732trrr
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c732t⟩
theorem c732tlll_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlll.values = true := by
  decide +kernel
theorem c732tllr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tllr.values = true := by
  decide +kernel
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c732tlll c732tllr (by decide +kernel) c732tlll_closed c732tllr_closed
theorem c732tlrl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlrl.values = true := by
  decide +kernel
theorem c732tlrr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlrr.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c732tlrl c732tlrr (by decide +kernel) c732tlrl_closed c732tlrr_closed
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trll_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trll.values = true := by
  decide +kernel
theorem c732trlr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trlr.values = true := by
  decide +kernel
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c732trll c732trlr (by decide +kernel) c732trll_closed c732trlr_closed
theorem c732trrl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trrl.values = true := by
  decide +kernel
theorem c732trrr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trrr.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c732trrl c732trrr (by decide +kernel) c732trrl_closed c732trrr_closed
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 734631277
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10334ccc3fc3ff03f33f3033c3c3000c0c303cc3cf0
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf33c33b3ce00cf00e0c383320f34fcd0fcb30e
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 734695277
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133303cc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c33c0380ce0ff4ffd0fcb0ce
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 734703277
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c7ff000c3c30f3c0ccc
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3ce30cf00e0ff4ffd0fcb0ce
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 734711277
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf38c330ccf0ce3ff43f2c0383ce
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 2078567277
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f0c40f1f3c4ccc00c00f00fc0fcc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f38c333ccccce0fcb00ec33b3ce
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 3358567277
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc038cce30cc0f100c0cccf0c43f2
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 8478567277
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330c3f00ecc38ccefcc40f100c0cccf0c43f2
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 12318567277
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff10fcbcf103c4cf13fc7c313cc4fcc00c0ccc30c7f31
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc30f00ccc330ccc3cecf3b0cecc380ce3338fce
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 16158567277
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcf13fc7ff1f0c40f100c0ccc3f30cf1
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30cc3333ccf3cec338cce0f38fce
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 21278567277
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f13f33c3100c00f03333f31
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f38c333cccccec03b30ec33b3ce
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 22558567277
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330cff00ecc38ccefcc40f100c0cccf0c43f2
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 862615277
noncomputable def c744tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ccccc3f0f0ff3c00330000c33030fc0c03330
noncomputable def c744tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ccccf33030ccccc303f0ccfc3330cc
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c744tll c744tlr
noncomputable def c744trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2300c8f0323ccc8cccd30334f0cd03334f3cd
noncomputable def c744trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cf30330f0ccc30e00fc8c3f2300383033
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0xfcc3300), c744t⟩
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tll.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tlr.values = true := by
  decide +kernel
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trl.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744trr.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 862623277
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf2b8078af8ec7b8ae24f3b2b8078554027b8ae24f2f1e807893cec7a01e24f2f1ee2b893c000f8f62453b2b800050c000e000e450f1e800018000000000602ea38000180baae000143009e807893c
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x194e080007b0538255d40000e080790f15c5d01e2000f1d65750000382000e01e3d16eab80787a9ecae01e1ea65750003c1d00018f60a055750003c1d00003c7b074003e2b87c9
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x123c3fba95788f0feea8f643c56f8a3d90003be24f643c56f880790f1ebe295d4000ef893d90f0fd5e8f643c3f5795750f0fd5e00015c3f4780788000eb295d43c3f5793d90003be2
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc7b87ea32fb1ee1fa8cb000e003232eeabe1fa8abecaf87ea2ac09ee1fa8cb8f635c3fbaa578d70feea4f635c3fba8004d70feea4f623c3fbaa3d88f0feea55e35c3fba800061fa483
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2574982905578) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32480691726) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xf1ec7b18ae003c0f15ae1e3c3c0018000), (unpackWindows 18 3 5 0x3b1ede3d027bd95eeabc7b24f6403ca3d8a7b195e2abc4078caea55d400240038000), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2574982905578) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32480691726) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 862695277
noncomputable def c746tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cc03f3033cc3c333f0cc3cf33f3f0fc033f030000c330303cfc030cc
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0323c3cbc0323fff7fffd3c0c8f0fdfc3f400f13ff33ffccf03f43ffd
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c746tll c746tlr
noncomputable def c746trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce30f38c0ce3003bc00ef03383ff23ffc8f3f200fc833f2fcfcbfff2
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc0f333cccff3330fcccf033fc0cfcfce03f38cfce0c0cc3333
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c746t⟩
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tll.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trl.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 926567277
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c33c038c3303c403033303f2
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 1054567277
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc4ccc00c00f00330fcc
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc03330cf0cec03830ecc3b3ce
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1118575277
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0320fcb00e33300f100c0c3000300cd
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 1118583277
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c400dc037ccc00c4c0c00c0c3033300f1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccff2ffcb00ec3c83f2f33703203cb3f2
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 1118591277
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33003b00e00cc0cd00c0ccc03c43f2
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 1118615277
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330fcb00ecc380f100c033033300cd
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 1118623277
noncomputable def c753tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0cccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c753tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd003c43f31cfcc40cf10ccc73fcc00cc73ccccc3303cccccf333331
noncomputable def c753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c753tll c753tlr
noncomputable def c753trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30e30038cc0e30fc8ccf200fc8cff2303c8c33233cc8c03230f34cfcd330c80cf2
noncomputable def c753trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cccfce0c0ccccce303380cce30f383c33
noncomputable def c753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c753trl c753trr
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c753t⟩
theorem c753tll_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tll.values = true := by
  decide +kernel
theorem c753tlr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tlr.values = true := by
  decide +kernel
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c753tll c753tlr (by decide +kernel) c753tll_closed c753tlr_closed
theorem c753trl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trl.values = true := by
  decide +kernel
theorem c753trr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trr.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c753trl c753trr (by decide +kernel) c753trl_closed c753trr_closed
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 1118631277
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3ce30cf30e0fcb00ec3383cd03c40cd333003033c0ff03f30332
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 1118639277
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c03b30e30cc0cd00c0ccc03c43f2
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 1118655277
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdf030ccc00c0c303033ccc
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffcb00e30cf3f2f3f70320fc8ff2
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 1118695277
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf33c33b00ecc3b3ce03f40f10fc4ccc00c03f03f303f2
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 1118703277
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc333ccf0cec03b30ecf383f103f4fcc00c0ccc03c43f2
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 1118711277
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330fcb00e03c403033300fd
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 1118719277
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc3f3cf3b30ec338c330fc83f103f4fcc00c0ccc03c700e
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 1182575277
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1525000391dc494000e474003b1f4c243e2e00330f0000000328192a40001432f89000050c000000006024a38000180be2e00006000038003814
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe0031f0f17c0000bb201f0063ef4800031f44830000fa24e08078000060e54940000e0b125000038200000194e08000018fa1e
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3400540371293) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x31f4031e00300018000), (unpackWindows 9 3 5 0x62f801f07c5ef894952c494a9280038000), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3400540371293) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 1182583277
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x270a000050dcea8000143754500002813eb200334f214500002810000000ca075498000814000e000e0533ac800018000000000602703800018085260002050003b1f6d24
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc7d920c003800c7c3cea800166ab59d0000cb201f4063f368078000060e0000063ec780000065382d674000e99693800003820000fb24e0a70a00059aa
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2832530946589) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x31f6031e00300018000), (unpackWindows 10 3 5 0x359d00fa3eb39d5270a6a93852749c00038000), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2832530946589) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 1182591277
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e0000143800000653820000fb24e0b2dd0003a650000000ca05add0003a65d674000e9972d6800ad4c3eb2002b4f1ad6800ad4c000e000e05000000001806eb200006033ac8000180000ea7db493596800ad4c
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x359d000a9d36b74002a74f2dd000a9d30000a7d920f59681536ea3eb2054dba8003800a7c36b5a054dbab59d0000caa01f4053f369add0000caacea80001438000014fb1ecb7400032ab2d681536ea
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1901059900686) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x29f6029e00280018000), (unpackWindows 10 3 5 0x359d65ba6b7403e8faceb2dcb5ad6b40038000), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 2) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 2) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1901059900686) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 1182615277
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330ccc0333c0cccfc330f0cf3c33ff00fcc03330cccc33c30000c3303000cc33f30
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33334c3cd3033400f1033c40ccdccf303ccccf33030cc0fc333f0ccc3333fcc
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c38cf0e30038c3f233fc8cc0e333c8c0f2033c8c332300c8cc3233cc803f2
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cccfce0c0ccccce303380cce30f383c33
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 1182623277
noncomputable def c765tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33334c3cd003c43f31cfcc4c0cd0ccc733cccff303ccc0c33330cccf3333331
noncomputable def c765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c765tll c765tlr
noncomputable def c765trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c38cf0e30038c3f233fc8cc0e333c8c0f2033c8c332300c8cc3233cc803f2
noncomputable def c765trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cccfce0c0ccccce303380cce30f383c33
noncomputable def c765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c765trl c765trr
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c765t⟩
theorem c765tll_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tll.values = true := by
  decide +kernel
theorem c765tlr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tlr.values = true := by
  decide +kernel
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c765tll c765tlr (by decide +kernel) c765tll_closed c765tlr_closed
theorem c765trl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trl.values = true := by
  decide +kernel
theorem c765trr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765trr.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c765trl c765trr (by decide +kernel) c765trl_closed c765trr_closed
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 2) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 1182631277
noncomputable def c766tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0cc3c0f0f0cf3c33330000c33030cf0c33f30
noncomputable def c766tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc303c0ccf030300c3cfc33ff03ffc3300c
noncomputable def c766tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c766tlll c766tllr
noncomputable def c766tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff333cccccf3330cc0fc333f0c0c3303ccc
noncomputable def c766tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff34cfcd0ff3433cd30334cccd30f3733cd
noncomputable def c766tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c766tlrl c766tlrr
noncomputable def c766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c766tll c766tlr
noncomputable def c766trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c83f32cfccb3332330c8c3320ccc8cf32
noncomputable def c766trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38c00e33038c3f2033c8ccf200fc8cff2
noncomputable def c766trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c766trll c766trlr
noncomputable def c766trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccc3ce33f380cce33c3800ce30338ccce
noncomputable def c766trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccf33330fccc0333030cc3c33cf0cc3333
noncomputable def c766trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c766trrl c766trrr
noncomputable def c766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c766trl c766trr
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c766t⟩
theorem c766tlll_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlll.values = true := by
  decide +kernel
theorem c766tllr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tllr.values = true := by
  decide +kernel
theorem c766tll_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c766tlll c766tllr (by decide +kernel) c766tlll_closed c766tllr_closed
theorem c766tlrl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlrl.values = true := by
  decide +kernel
theorem c766tlrr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlrr.values = true := by
  decide +kernel
theorem c766tlr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c766tlrl c766tlrr (by decide +kernel) c766tlrl_closed c766tlrr_closed
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c766tll c766tlr (by decide +kernel) c766tll_closed c766tlr_closed
theorem c766trll_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trll.values = true := by
  decide +kernel
theorem c766trlr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trlr.values = true := by
  decide +kernel
theorem c766trl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c766trll c766trlr (by decide +kernel) c766trll_closed c766trlr_closed
theorem c766trrl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trrl.values = true := by
  decide +kernel
theorem c766trrr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trrr.values = true := by
  decide +kernel
theorem c766trr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c766trrl c766trrr (by decide +kernel) c766trrl_closed c766trrr_closed
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c766trl c766trr (by decide +kernel) c766trl_closed c766trr_closed
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 1182639277
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cccc33300cccfc33ff0cf0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcd300c8cccd003c4c0cd30f373cccccf3330cccfc3030cc0f3333fcc
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0e00338cc0e33fc8c00e30c38ccf200fc8c0f230cc8cf32033c8c3f2
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccc3333cf0cc0333ccccc3033cc0ccc3ce03338ccce33f383c33
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 1182655277
noncomputable def c768tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ccf3c3300ccf0333330000c33030cf0c330f0
noncomputable def c768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032303f4ccfd30ff73ccc0c33330cc0f33000f1
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c768tll c768tlr
noncomputable def c768trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce30038cc0e30c38ccf230cc8c0f2033c803f2
noncomputable def c768trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333cf0cc03330cccf303303338ccce0c0cc3c33
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c768t⟩
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tll.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlr.values = true := by
  decide +kernel
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trl.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trr.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 1182695277
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330ccc0333c0c0ffc333f003fc33ff0cf3c33f30cc3c33c30000c33030cccc033f0
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fd303f4ccfd003c43fcccff300ff10cf303ccccf33030cc0fc333f0ccc33333cc
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30e30038cc0e03fc803f230fc8cff2033c8cf32303c8cc3233ff4c03230cc8ccf2
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f33ccccc3f3300ccc3c33cf0cc33330c0ccc3ce33f380cce00338c0ce3333b3033
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 1182703277
noncomputable def c770tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0cccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff4cffd303f43ff1cffc4ccfd0cfc73fcc003c73ccccc3303cccccf3333f1
noncomputable def c770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c770tll c770tlr
noncomputable def c770trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ce33c3800ce33038cff230038c30e00fc80cf2333c8cf32330c8c332303c8c3f2
noncomputable def c770trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33ccccc03330cccc0f330f0cc3033cc0cc0fce33338c3ce33f3b3c33
noncomputable def c770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c770trl c770trr
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c770t⟩
theorem c770tll_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tll.values = true := by
  decide +kernel
theorem c770tlr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tlr.values = true := by
  decide +kernel
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c770tll c770tlr (by decide +kernel) c770tll_closed c770tlr_closed
theorem c770trl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trl.values = true := by
  decide +kernel
theorem c770trr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trr.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c770trl c770trr (by decide +kernel) c770trl_closed c770trr_closed
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 1182719277
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0cccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc8cf32300c8c3fd33ff4cc32303f73fcc003c73ccccc3303cccccf30ccfd
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfce33338c3ce30338cf0e003380cce33038cff23003803f2033c8ccf230fc8c30e
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff30cfcc3f33cfccf33f3ccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 5086567277
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3800ec0380f100c0ccc3f303f2
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f30fccc33c33b3ce00ccf33
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 6366567277
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cec03b30ec3380f100c0ccc3f303f2
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3c0f330cc3333ccc3f3
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 8926567277
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc03b30e30cc0f100c033033303f2
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 12766567277
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc3f30ccf3ce30ccf33cc383f2c038fcc00c0ccc03c70ce
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 19166567277
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ff00e30cc0f100c0ccc0fcbc33
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 21726567277
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0ffcf3b30ec338c330fc80f10fc4ccc00c03f03f3300e
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 23006567277
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3303ff3cecc3b0ce30cc3f10fc8fcc00c0ccc03c700e
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 24286567277
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xffc038c3303c403033303f2
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 25566567277
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcc33c33b3ce3ccc3f2c038fcc00c0ccc03c730e
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 2596999277
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcbff2c0f83f2c0c80f2c3cb3f2
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 15396999277
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd30c40f1c3c4ccc00c0c303033ccc
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0f80fec3f8ff2c0c83f2cfcbff2
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 101039277
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33333f030330f000c0c3003c03f0
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f13f33fcc03c43f1
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c783tll c783tlr
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fffecff8ffe0c0f0feffcb03ecfcb0cdc0c83f23fc83fe
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 165039277
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ccc00c0c3033300f1
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0f03ecfc8ff2ffc8303
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 229039277
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103370cd3333ccc00c0c3030300f1
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033fcbff2c3c83f2cfcb03e
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 421039277
noncomputable def c786tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c33f300c3c33c30000c33030030c33330
noncomputable def c786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3300c0c0c3303ff0cf3c033f0ccfc33ff0
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c786tll c786tlr
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0cc33e300f8cc3e33cf80f3233f34033230f34c0cd3333403cd03f3403f2
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c786t⟩
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tll.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlr.values = true := by
  decide +kernel
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 485039277
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30340031003c430cc0c0303c0c0f33333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c00030cc0cc33e300f8cc3e33cf800f230cc8cf32300c8cccd30f34cfcd330c803f2
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 549039277
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0cdcffc030cc0f33330f0cf3c03330000c330300fcc333f0
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0cc33e33cf8030300fc8c03e30f34cfcd030c80c3e
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 805039277
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0fc8cf1f3c40cdf3300f100c0c3033330f1
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfffe0ccf3330ffb3fe3fcbff2c0f8ffe
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 869039277
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103370cd3333ccc00c0c30f0300f1
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf333fcbff2f3c83f2cfcb03e
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 1061039277
noncomputable def c791tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5eaa000d1317aae1ed44caa16d9e34f2a858e78d3c3c1639e34f0f05b678d3c00003c3ec700038003814000f878e050f05800018000000000602a85800018000013c3c600000370fb1c
noncomputable def c791tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e0000f0b755461edc2d0001878ca04f05cf0f6e80000000ca075540003c2dd5bb87b678356e80039e005bb87b67820bd370fb5482f43c3ed510bd370fb5405ba000e782a85cf0f6e8
noncomputable def c791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1150261721940) c791tll c791tlr
noncomputable def c791trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cf6e3af97ab3db8ebe002c01e3af80784f0f58ed5513c3d6d97ab0078ebed550000163800000653820000f194e0800b3db3c75002c01cf1d57ab0073c755eacf6cf1d4078000058e
noncomputable def c791trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x10bd36787db82f4d9e1f6e0bd0e787db000039e1f6d0bd0e787db0000d9e1f6d7aabdb87a3000e01e1f0e0bd3db3ae282f401ceb890bd3db3ae25eaa01e1e8c003bdb87c3
noncomputable def c791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1150246402786) c791trl c791trr
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32314940461) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd9e073c3db800f0f6cc039cf0fc3db878c0018000), (unpackWindows 11 3 5 0x105e90bd2f56002cbd540781e0baa17aaa00038000), c791t⟩
theorem c791tll_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tll.values = true := by
  decide +kernel
theorem c791tlr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tlr.values = true := by
  decide +kernel
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1150261721940) c791tll c791tlr (by decide +kernel) c791tll_closed c791tlr_closed
theorem c791trl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791trl.values = true := by
  decide +kernel
theorem c791trr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791trr.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1150246402786) c791trl c791trr (by decide +kernel) c791trl_closed c791trr_closed
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32314940461) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 1125039277
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c430cc0f33000f1cf3c333f0000c33030cc3c33ff0
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccccf3e00ccc333300fc8c03e03334c3cd33f34c33e
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 1189039277
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3343cdcf370f13f33fcc03c40cd
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ecfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccfcfe03fb0fe33fb3fe
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 2597079277
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c4ccc00c0c30f033ccc
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3fcbff2c0f83f2c0c8cf2f3cb3f2
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 15397079277
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0c40f1c3c4ccc00c0c30f033ccc
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc0f8cfef3f8ff2c0c83f2cfcbff2
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 101119277
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc330ccc00c0c300333ccc
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c03ecfc8ff2ffcb03e
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 165119277
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f03ecfc8ff2ffc83c3
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 229119277
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103f70fd3333ccc00c0c3030300f1
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3c0f80fecfc8ff2ffcb0fe
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 421119277
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3303f403f2300f830cc000c3303003c3000f1
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
