import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c328M : Machine 4 := unpackMachine4 8989988657
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4303c0f0f3f3f0fc3c3fcf0fffc03f300ccc3f3300f0c000300c0c3f030ff0c3ff30
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0cc383f0e3ff34fccd3cf3403023c33400f100334f331030c4fc313fcc40ccd
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 8990148657
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0310f0f00031fffc3fcf0fcfc0303cffcc3fc30fccc3f030000c030300f0c3f0f0
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc380c0f00c08000203008330e3cf34f0cd3f33400f13ccc4ff3100334ffcd
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 8990628657
noncomputable def c330tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c330tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3fff00c0f3f3f00f3c3fcf00cfc03ff0
noncomputable def c330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c330tll c330tlr
noncomputable def c330trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33400cd3c334ff313c0c4fc313ccc400f1
noncomputable def c330trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c330e0fc3803323cf340fcd3ff340f32
noncomputable def c330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c330trl c330trr
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c330t⟩
theorem c330tll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tll.values = true := by
  decide +kernel
theorem c330tlr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlr.values = true := by
  decide +kernel
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c330tll c330tlr (by decide +kernel) c330tll_closed c330tlr_closed
theorem c330trl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trl.values = true := by
  decide +kernel
theorem c330trr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trr.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c330trl c330trr (by decide +kernel) c330trl_closed c330trr_closed
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 8991428657
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0fccc3ff30fc3c03c30000c03030fc0c3fc30
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc310f3f000313c0c43c3cfcfc3fff00c0f030fc
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3cc34ff0d00334f00d3fcc400f100fc4fc0d
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f0cc383f0e0003c300e3cf34ffcd00cc83c0e
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 8991748657
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0310f0f00031fffc3fcf0fcfc0303cffcc3fc30fccc3f030000c030300f0c3f0f0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0cc383f0e00fc80332033c80ff23cf34f0cd3f33400f13ccc4ff3100334ffcd
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 10269028657
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f03c3cff3c3f3f0fffc3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc380c0f3ff3400020cc38f0cd3f334ff313f0c4f331003c4f3cd
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 10269188657
noncomputable def c334tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x229bb2acaa804aecab2aa229b806caa804ae01b2aa006bb2acaa8000a0001232298800048c00000000600a9280001808a4a000060006b806caa8
noncomputable def c334tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x128b2ac4d48a62eab1352298806c4d404a201b1352298b2ac4d404aec53aaa229bb94eaa88a6eeab2aa012bbaacaa88a6ec53aaa012bb94eaa8
noncomputable def c334tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28918336168) c334tlll c334tllr
noncomputable def c334tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x251480036154c52000e2c400000032810152000d855314800361504a2e53935005480002818a62c539350128b14e4d48a62e5393513148000281
noncomputable def c334tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30d8abb94c52362aee5314a9d58b19452a7562c400929d58b14c5356562c6514d5958b14c5236562c65148d958b1002436562c400955958b1
noncomputable def c334tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548123580593) c334tlrl c334tlrr
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79652635860) c334tll c334tlr
noncomputable def c334trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13148d9565d94523655976514a9cabb90024a72aee40030d9565d9453562aee4009558abb90024362aee4003558abb94c53562aee5314a9cabb9
noncomputable def c334trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2806c5268a6201b149800929d565d0000c538c0800032ac91a00255655975314a9d565d000d5655975314d59565d94535655976514a9d565d
noncomputable def c334trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430162525) c334trll c334trlr
noncomputable def c334trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aac94a0000c53a52a298b94e52604a2e53949800032ac94a04a2eab149a298b14e5268a62cab1498128b2ac5268a62eab1498128b14e526
noncomputable def c334trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24a729d1c009558a7474c52a729d1e514a9ca74700243629d1d314d58a74700003629c5d3148d8a74794523629d1e514d58a747
noncomputable def c334trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60090698) c334trrl c334trrr
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79591556390) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548137765817) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x29d5ab2a3655ca7314e7558cab003629caab1436280018000), (unpackWindows 9 3 5 0x1204a314c6514a629015200180028000), c334t⟩
theorem c334tlll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlll.values = true := by
  decide +kernel
theorem c334tllr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tllr.values = true := by
  decide +kernel
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28918336168) c334tlll c334tllr (by decide +kernel) c334tlll_closed c334tllr_closed
theorem c334tlrl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlrl.values = true := by
  decide +kernel
theorem c334tlrr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlrr.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548123580593) c334tlrl c334tlrr (by decide +kernel) c334tlrl_closed c334tlrr_closed
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79652635860) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trll.values = true := by
  decide +kernel
theorem c334trlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trlr.values = true := by
  decide +kernel
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430162525) c334trll c334trlr (by decide +kernel) c334trll_closed c334trlr_closed
theorem c334trrl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trrl.values = true := by
  decide +kernel
theorem c334trrr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trrr.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60090698) c334trrl c334trrr (by decide +kernel) c334trrl_closed c334trrr_closed
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79591556390) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548137765817) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 10269828657
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cffcd00008330e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 10269988657
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4303c0f0f3f3f0fc3c3fcf0fffc03f300ccc3f3300f0c000300c0c3f030ff0c3ff30
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c330e0fc3800023cf34ffcd00c080ccd00334f0cd3fcc40c313f0c4f331003c4fccd
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 10270148657
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cffcd00008330e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 10270628657
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3fff00c0f3f3f00f3c3fcf00cfc03ff0
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34f0cd3f33400f13f0c4f3313fcc400cd
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c330e0fc38033203f34ffcd000c80f32
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 10271428657
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c000f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4f0313f0c430fcfffc0303c0f0f03cfc
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334ff0d3c334fc0d003c403f13c034f30d
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c3f0e0003c3c0e3ff3400320c038330e
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 10271588657
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cffcd000c8330e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 10271748657
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e0303c0ff2003c803f20cc38f3cd3ff34f0cd3fcc400f13f3340032
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 11612868657
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c7f3103c7ffcfcf3cfcf0c7c3cffc0c3cfcc0030f0c0330f3c0f3c
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c380033038fcdff34ccdf037f0df337c0e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 11804868657
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38f0efc38c0ef334fcdff37c0e
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033cc0f030c3c3003fc0f
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 11932868657
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c380033038fcdff34ccdf037f0df337c0e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 12124868657
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c380033038fcdff34ccdf037f0df337c0e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 12316868657
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303ff0e0c38f0e00ccc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 12444868657
noncomputable def c347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c347tll c347tlr
noncomputable def c347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc03330cfc330c38f0eff34c0ef03bf0e
noncomputable def c347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0ff3cfff3003fc0f
noncomputable def c347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c347trl c347trr
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c347t⟩
theorem c347tll_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tll.values = true := by
  decide +kernel
theorem c347tlr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tlr.values = true := by
  decide +kernel
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c347tll c347tlr (by decide +kernel) c347tll_closed c347tlr_closed
theorem c347trl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347trl.values = true := by
  decide +kernel
theorem c347trr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347trr.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c347trl c347trr (by decide +kernel) c347trl_closed c347trr_closed
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 12572868657
noncomputable def c348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c348tll c348tlr
noncomputable def c348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f37f0d0fc7ff1f034ccd
noncomputable def c348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ff0ef03830e3c38033
noncomputable def c348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c348trl c348trr
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348tll_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tll.values = true := by
  decide +kernel
theorem c348tlr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tlr.values = true := by
  decide +kernel
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c348tll c348tlr (by decide +kernel) c348tll_closed c348tlr_closed
theorem c348trl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trl.values = true := by
  decide +kernel
theorem c348trr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trr.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c348trl c348trr (by decide +kernel) c348trl_closed c348trr_closed
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 12636868657
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c380333038fcdff34ccdf037f0df337c0e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 12764868657
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c0f3fc380330fcc30e303bc0e3f37f0d3337ccdff34f0e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 14109028657
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f3300fcc3ff300f0c3fc30000c03030fc0c03330
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c430fc0f3f0f031fffc0303c033c3fcf0fcfc03c3c
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334ff0d00334f0cd3c034fc0d3fcc400f100fc4f30d
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0cc383f0e000fc300e3cf34ffcd00c083c0e
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 14109188657
noncomputable def c352tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x127806caa8001e01b2aa0067806caa88a5e01b2aa0002800048c00000000600a9280001808a4a0000602298800048c
noncomputable def c352tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2298b2b64d401a201b1352298806c4d404a201b1352297dab6aa88a5ecadaaa0127b2b6aa8019f6adaaa0127dab6aa8
noncomputable def c352tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27836246696) c352tlll c352tllr
noncomputable def c352tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x251480036150152000d854d1480036154c52000d85531480002818a636ad9350128dab64d401520000a040000003281
noncomputable def c352tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x243656cf53148d95b3d94523656cf40030d95b3d4c52000e2c651480038b100003656cf4d148d95b3d
noncomputable def c352tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898856138929) c352tlrl c352tlrr
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79644288212) c352tll c352tlr
noncomputable def c352trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1314d6d58d94c5236563665148d958d90024365636400956d5b3d34535b56cf5314d6d5b3d94535b56cf40030d958d9
noncomputable def c352trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a201b1498068806c5268a6201b14980005ab691a00255b5636400032b63020000cada468002806c526
noncomputable def c352trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548214618329) c352trll c352trlr
noncomputable def c352trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30d8a7c70000cada5280005ab694a00003629e5e298dab65268a62cad9498128b2b652601a36ad9498128dab6526
noncomputable def c352trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x255b29f1d314d6ca7c794535b29f1c00356ca7c74c523629f1e5148d8a7c700243629f1cd14d6ca7c7
noncomputable def c352trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898870323143) c352trrl c352trrr
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28104680742) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 896359229) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16ad995b56d51b2a01b00018000), (unpackWindows 11 3 5 0x48128c53101a328a53149a29015200180028000), c352t⟩
theorem c352tlll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlll.values = true := by
  decide +kernel
theorem c352tllr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tllr.values = true := by
  decide +kernel
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27836246696) c352tlll c352tllr (by decide +kernel) c352tlll_closed c352tllr_closed
theorem c352tlrl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlrl.values = true := by
  decide +kernel
theorem c352tlrr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlrr.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898856138929) c352tlrl c352tlrr (by decide +kernel) c352tlrl_closed c352tlrr_closed
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79644288212) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trll.values = true := by
  decide +kernel
theorem c352trlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trlr.values = true := by
  decide +kernel
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548214618329) c352trll c352trlr (by decide +kernel) c352trll_closed c352trlr_closed
theorem c352trrl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trrl.values = true := by
  decide +kernel
theorem c352trrr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trrr.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898870323143) c352trrl c352trrr (by decide +kernel) c352trrl_closed c352trrr_closed
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28104680742) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 896359229) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 14109828657
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f03c3cfcfc3f0f0ff3c3fff00fcc03330fccc00c30000c3f030ff0c3ff30
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e030fc03023cf34ffcd0cc38f0cd03334ff313f0c4f331003c4fccd
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 14109988657
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc380c3f3c3340ccd00c08f031030c43330000c3f0300c0f000f1
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 14110148657
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f0f031fffc3fcf0fcfc0303cffcc3f3300fcc3fc30000c3f0300ccc3f0f0
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc380c3f00c08000203008330e3cf340ccd3f33400f13ccc4ff313c334ffcd
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 14110628657
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0310cfc03ff00c0f030f0000c3f0300ccc03cf0
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0f320cc380fcd3c3340ccd00f340332
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 14111428657
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3300fcc3ff300f0c3fc30000c03030fc0c03330
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc310c3f03cfc3c0c4303cff3c3f3f0fffc03c3c
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334ff0d00334f0cd3c034fc0d3fcc400f100fc4f30d
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0cc383f0e000fc300e3cf34ffcd00cc83c0e
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 14111588657
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2cdf6adaaa0007dab6aa88a5f6adaaa2297b2b6aa82cde01b2aa0007b2b6aa82cdecadaaa0007806caa8000acada670002dab699c000a000123000000001802a4a000060229280001808a620001232297806caa8
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd95b3d4c52000e2c671480038b14c52000d85400056c72810152000d85671480036154c520000a04b38dab64d401520000a04b38b2b64d42ce201b1352298b2b64d48a636ad93500000003281
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399059668) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2806c5260000cad8e080005ab63829c535b563640598d958d94c535b56364059d6d58d94c523656366714d6d5b3d01675b56cf400056d5b3d9c523656cf40598d95b3d4c535b56cf67148d958d9
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x59d6ca7c74c535b29f1e714d6ca7c79c523629f1c00056ca7974c523629f1c0598d8a7c7000b6ad9538b38dab6526000acad9538b38b2b65262ce201b149a298b2b65268a636ad94980000d8a797
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399059750) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311187229501) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16ad995b56d51b2a01b00018000), (unpackWindows 8 3 5 0x16659c6298ce294c5202a40028000), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399059668) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399059750) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311187229501) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 14111748657
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc380c3f00fc80332033c80ff23c334f031003c43330000c3f0300c0f00ccd
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 15452868657
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4c31fcf3cfcfff3c31
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c360tll c360tlr
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e000cc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 15644868657
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034ff1ffc4c0d03c4cf1f0c4f31fcc7cf1
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e3f37fcdfc34ccdf33400e
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f0cfc0ff0f0c03f000c303030cc3f
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 15772868657
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e000cc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 15964868657
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e000cc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 16156868657
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e00ccc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 16284868657
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff1f037f0dfcc40f130c7c313cc7cf1
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff0e00ccc33f03830e3f37fcd3038f0e
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fc03ffccfcf3ffccc3f
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 16412868657
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7ffc33f3cfc3ff0c31
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37c0df3c43f1ffc7f0d
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fff0ef03830e3c38033
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 16476868657
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e00ccc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 16604868657
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31f3f3ffc30c4f31
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bfcd303bccdf037f0d3334fcd
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0f33c3bf0e00cc3f3
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 16669028657
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fc0c0f3f03c3c3f0c0f0000c3c030fc0c3c0f0
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc034f3f1fcfc7f0f1fc0c400f13c3c433f1
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330efcc08f00efc0383302fc334f002fc008f302
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0fc3c3f3f0fff03ffcc38303f3c0fc0c3f
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 16669188657
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fccc3f0cc383302ccc0b330e303c4f031003c4303c000c3f030cc0f0f0cd
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 16669988657
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300ccc3f3300fcc03c30000c03030fc0c3fc30
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c400313c0c4303cff3c3f3f0fffc03c3c
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c371tll c371tlr
noncomputable def c371trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334f0cd033340c0d3ccc4ff31003c400cd
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc330e0fc3833023ff34000200c083f02
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trl.values = true := by
  decide +kernel
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 16670308657
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3c33433020cc38f031000c3f0300c0f000f1
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 16670788657
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400f13c3c7f0f1fc0f0f031000c3f0300c0f3f031
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc0c3f0f0fcfc3f0cc38f30e0ccc8f332fcccbf30e
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 16670948657
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332fcccbf0cdfc0c833323c0c400f1000c3f0300c0f0f0cd
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3fff0fff03f030fc3c3f3cc3bf30efc3cbf00e0cc38f03f
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 16671588657
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ce36ada75005480002818ce2cada752338806c9d42ce2cada750b38dab69d4000b6ada672338800048c000acada672292800018000000000600a928000180000a0001230b38806c9d4
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x598d958d99c663656364059d6d5b3d9c663656cf400056d5b3d9c675b56cf671980038b100003656cf405480036150000000ca0400056c72819c52000d8540598d95b3d
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685562520193) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2337b2b6aaa001f6adaaa8007b2b6aaa2cde01b2aaa337806caaa2cdecadaaa8b38806c5268ce201b14980005ab63829c675b5636400032b6382000a01b1498007806caaa
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59d6ca7c79c675b29f1c0598d8a7c700003629e5c00056ca7979c663629f1c002dab654e2ce36ad9538b38b2b654e8cdf6adaaa8002b2b654e8ce2cad953a338dab654e
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770907531946) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24116025561) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16ad995b56d51b2a01b00018000), (unpackWindows 8 3 5 0x9c6602ce33896719c5202a40028000), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685562520193) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770907531946) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24116025561) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 16671908657
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc33320cc380c3f3c0c400f1000c3f0300c0f0f0cd
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 18012868657
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc30f0f3c33f00cc333000c3030f0c3f30
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7f3103c4cf1f3f3ffcf0f0f3cfcf3c31
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bfcd303bc0e3337ccdffc7c0dfc34fcd
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffc0c03f30ffc03fc38003300cf03
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 18076868657
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fccc3f0cc0c330eccc3b3303303c4f031003c4303c000c3f030cc0f0f0cd
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 18204868657
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc38003cc3bc0e0c38f0eff37ccd3f37f0dffc7c0d3334c0e
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0ffc30f0ccc3f30f3c3030cf03fc0c303300fc03cc0f0c3
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcf3ffcfc33f30ffc3fccff0ff
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 18332868657
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7c31f3f3ffc30c4f31
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c38fcdfc34ccdf337fcd
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf03000cc03f00ff03
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 18524868657
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3bfcd3337ccd3f34c0e
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf03000cc03f00ff03
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 18716868657
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c4f31fff0c31f0c7f31
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c38fcdfc34ccdf337fcd
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf3300ccc33f0cff33
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
