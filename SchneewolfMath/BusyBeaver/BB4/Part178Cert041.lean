import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3619M : Machine 4 := unpackMachine4 11375517217
noncomputable def c3619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833230f8f3e0fc4cfd00c00f003c4ffd
noncomputable def c3619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3fff3f0cff33f3cfc0f
noncomputable def c3619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3619tl c3619tr
noncomputable def c3619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3619t⟩
theorem c3619tl_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tl.values = true := by
  decide +kernel
theorem c3619tr_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tr.values = true := by
  decide +kernel
theorem c3619t_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3619tl c3619tr (by decide +kernel) c3619tl_closed c3619tr_closed
noncomputable def c3619 : VerifiedNonhalting4 := ⟨c3619M,
  GhostNGram.check_neverHalts c3619M c3619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3619t_closed)⟩
noncomputable def c3620M : Machine 4 := unpackMachine4 15212957257
noncomputable def c3620tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x680077542f660def0b0bd9c77bc2c2f67bdef0b0bd9c63bc2c00000000600bd9801bc2c2f6608ef0b0bd9ee3bc2c
noncomputable def c3620tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28007aa50000000ca040002fe7281035c0003674006c76b77c016f18addf005bee2b77c001a0daddf0006ef6b77c
noncomputable def c3620tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24564119420) c3620tlll c3620tllr
noncomputable def c3620tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd7463bdad2dddbdc76b40d7001bdad035c08ef6b4b770371dad2ddc08c76b4b774631dad2dddb8c76b4b774771dad
noncomputable def c3620tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c76bfdd017a08aff3405ec62bfcd017bb8aff34000036bfb5035c0def6b40d7477bdad035dbdef6b40006f6bfb5
noncomputable def c3620tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57829211565) c3620tlrl c3620tlrr
noncomputable def c3620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787858136493) c3620tll c3620tlr
noncomputable def c3620trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b3c023b8edecf11dc63b7b3c6f718edecf0006e3b7b3c6e318edecf000463b7b3c02318edecf118c63b7b3c03718ed
noncomputable def c3620trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf5697000bb5ffa7805480003830001b5fce0fb3c6f7b8edecf1b8ee3b7b3c037b8edecf11dee3b4002800048e
noncomputable def c3620trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4070628899053) c3620trll c3620trlr
noncomputable def c3620trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbd982315e3001b1ded6ec006ef7b5bb2f66004578c05bee3b5bb001a006d6ec05b823b5bb016f18ed6ec006837b5bb
noncomputable def c3620trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17bbdae7fc05e836b9ff017b1dae7fcbd9ef715e32f67b8c578cbd983715e32f671dc578c002c57fbf7
noncomputable def c3620trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 814372558307) c3620trrl c3620trrr
noncomputable def c3620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114816663) c3620trl c3620trr
noncomputable def c3620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4070555257069) c3620tl c3620tr
noncomputable def c3620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 5 0x1b5ff7bdc77b06f7b8ee31d823b0037bdc63b88371dc6318c41188011ded71dac1b5ee2b8c5608ac0038000), (unpackWindows 6 3 5 0x5e80b72f6600340028000), c3620t⟩
theorem c3620tlll_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tlll.values = true := by
  decide +kernel
theorem c3620tllr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tllr.values = true := by
  decide +kernel
theorem c3620tll_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24564119420) c3620tlll c3620tllr (by decide +kernel) c3620tlll_closed c3620tllr_closed
theorem c3620tlrl_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tlrl.values = true := by
  decide +kernel
theorem c3620tlrr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tlrr.values = true := by
  decide +kernel
theorem c3620tlr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57829211565) c3620tlrl c3620tlrr (by decide +kernel) c3620tlrl_closed c3620tlrr_closed
theorem c3620tl_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787858136493) c3620tll c3620tlr (by decide +kernel) c3620tll_closed c3620tlr_closed
theorem c3620trll_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620trll.values = true := by
  decide +kernel
theorem c3620trlr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620trlr.values = true := by
  decide +kernel
theorem c3620trl_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4070628899053) c3620trll c3620trlr (by decide +kernel) c3620trll_closed c3620trlr_closed
theorem c3620trrl_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620trrl.values = true := by
  decide +kernel
theorem c3620trrr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620trrr.values = true := by
  decide +kernel
theorem c3620trr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 814372558307) c3620trrl c3620trrr (by decide +kernel) c3620trrl_closed c3620trrr_closed
theorem c3620tr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114816663) c3620trl c3620trr (by decide +kernel) c3620trl_closed c3620trr_closed
theorem c3620t_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4070555257069) c3620tl c3620tr (by decide +kernel) c3620tl_closed c3620tr_closed
noncomputable def c3620 : VerifiedNonhalting4 := ⟨c3620M,
  GhostNGram.check_neverHalts c3620M c3620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3620t_closed)⟩
noncomputable def c3621M : Machine 4 := unpackMachine4 15212957277
noncomputable def c3621tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x328100000aafe7281000b7aafeb77c2ddd7aafeb77c75dd7aafeb77cbbb73000f5c2c0000d0000775400000000001809e23d0000018001773000f5c2cdcf170000377c
noncomputable def c3621tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x50000048e9e2ee0000048e76e7801eabfdd001ae00007aeddcf1100003ff52dddbaafebfcd75ddbaafebfcd9e2ee00007aa50000001eabfb5000bbaafebfcd2ee7801eabfdd
noncomputable def c3621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474867877) c3621tll c3621tlr
noncomputable def c3621trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xf5697dcf1100000e9fc5dc900000383035db00000383000003d57f3832ee78000078d676e78000078d6000053d57fd9e016ee3d57fdaebbaee3d57fdae000a900000383
noncomputable def c3621trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2dddb01eab9ff75ddb01eab9ff016ee5fd7fbefbbaee5fd7fbef000bb01eab9ff017733d57f5e3bbb733d57f5e3dcf17000f55bb2ee780007fbc776e780007fbc7000055fd7fbef
noncomputable def c3621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55835579835) c3621trl c3621trr
noncomputable def c3621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1846835940766) c3621tl c3621tr
noncomputable def c3621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x3d57f000f5aafeb01eab000070000300000), (unpackWindows 19 4 5 0x75ddb2dddb000bb76e782ee78dcf1775dd72ddd7000b7bbb7301773dcf119e2eebbaee016ee001ae0000d0000500000), c3621t⟩
theorem c3621tll_closed : every (GhostNGram.checkLocal c3621M c3621S 3) c3621tll.values = true := by
  decide +kernel
theorem c3621tlr_closed : every (GhostNGram.checkLocal c3621M c3621S 3) c3621tlr.values = true := by
  decide +kernel
theorem c3621tl_closed : every (GhostNGram.checkLocal c3621M c3621S 3) c3621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474867877) c3621tll c3621tlr (by decide +kernel) c3621tll_closed c3621tlr_closed
theorem c3621trl_closed : every (GhostNGram.checkLocal c3621M c3621S 3) c3621trl.values = true := by
  decide +kernel
theorem c3621trr_closed : every (GhostNGram.checkLocal c3621M c3621S 3) c3621trr.values = true := by
  decide +kernel
theorem c3621tr_closed : every (GhostNGram.checkLocal c3621M c3621S 3) c3621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55835579835) c3621trl c3621trr (by decide +kernel) c3621trl_closed c3621trr_closed
theorem c3621t_closed : every (GhostNGram.checkLocal c3621M c3621S 3) c3621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1846835940766) c3621tl c3621tr (by decide +kernel) c3621tl_closed c3621tr_closed
noncomputable def c3621 : VerifiedNonhalting4 := ⟨c3621M,
  GhostNGram.check_neverHalts c3621M c3621S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3621t_closed)⟩
noncomputable def c3622M : Machine 4 := unpackMachine4 15212957477
noncomputable def c3622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fbc330ffccfdf3f7cfc00c0cfc03c4c3e
noncomputable def c3622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3622t⟩
theorem c3622t_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622t.values = true := by
  decide +kernel
noncomputable def c3622 : VerifiedNonhalting4 := ⟨c3622M,
  GhostNGram.check_neverHalts c3622M c3622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3622t_closed)⟩
noncomputable def c3623M : Machine 4 := unpackMachine4 16492957217
noncomputable def c3623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cc3ff33f403003c4c3e
noncomputable def c3623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3623t⟩
theorem c3623t_closed : every (GhostNGram.checkLocal c3623M c3623S 1) c3623t.values = true := by
  decide +kernel
noncomputable def c3623 : VerifiedNonhalting4 := ⟨c3623M,
  GhostNGram.check_neverHalts c3623M c3623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3623t_closed)⟩
noncomputable def c3624M : Machine 4 := unpackMachine4 17773117217
noncomputable def c3624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008cfdf3f4cf100c303003c7cf1
noncomputable def c3624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc33f0f8cfef3fbc3f
noncomputable def c3624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3624tl c3624tr
noncomputable def c3624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3624t⟩
theorem c3624tl_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624tl.values = true := by
  decide +kernel
theorem c3624tr_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624tr.values = true := by
  decide +kernel
theorem c3624t_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3624tl c3624tr (by decide +kernel) c3624tl_closed c3624tr_closed
noncomputable def c3624 : VerifiedNonhalting4 := ⟨c3624M,
  GhostNGram.check_neverHalts c3624M c3624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3624t_closed)⟩
noncomputable def c3625M : Machine 4 := unpackMachine4 17774717217
noncomputable def c3625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c3625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3625t⟩
theorem c3625t_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625t.values = true := by
  decide +kernel
noncomputable def c3625 : VerifiedNonhalting4 := ⟨c3625M,
  GhostNGram.check_neverHalts c3625M c3625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3625t_closed)⟩
noncomputable def c3626M : Machine 4 := unpackMachine4 21612957357
noncomputable def c3626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf833d33f4ffd3f300f100c03f033303f1
noncomputable def c3626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffffffc3ffcffcff03cfcf33ffbc33fccfff3
noncomputable def c3626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3626tl c3626tr
noncomputable def c3626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3626t⟩
theorem c3626tl_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tl.values = true := by
  decide +kernel
theorem c3626tr_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tr.values = true := by
  decide +kernel
theorem c3626t_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3626tl c3626tr (by decide +kernel) c3626tl_closed c3626tr_closed
noncomputable def c3626 : VerifiedNonhalting4 := ⟨c3626M,
  GhostNGram.check_neverHalts c3626M c3626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3626t_closed)⟩
noncomputable def c3627M : Machine 4 := unpackMachine4 21612957377
noncomputable def c3627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8cfd0ff4c3e3f300f100c03f033303f1
noncomputable def c3627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0ffcff0ffc3f33ffbc3333ccff3
noncomputable def c3627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3627tl c3627tr
noncomputable def c3627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3627t⟩
theorem c3627tl_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627tl.values = true := by
  decide +kernel
theorem c3627tr_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627tr.values = true := by
  decide +kernel
theorem c3627t_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3627tl c3627tr (by decide +kernel) c3627tl_closed c3627tr_closed
noncomputable def c3627 : VerifiedNonhalting4 := ⟨c3627M,
  GhostNGram.check_neverHalts c3627M c3627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3627t_closed)⟩
noncomputable def c3628M : Machine 4 := unpackMachine4 24173917217
noncomputable def c3628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30ffff333cfbc33f3ccffd0f080f100c033033f4c3e
noncomputable def c3628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3628t⟩
theorem c3628t_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628t.values = true := by
  decide +kernel
noncomputable def c3628 : VerifiedNonhalting4 := ⟨c3628M,
  GhostNGram.check_neverHalts c3628M c3628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3628t_closed)⟩
noncomputable def c3629M : Machine 4 := unpackMachine4 24175517217
noncomputable def c3629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffef0cfcff30f8cfd0fc80f100c03f00fc4cfe
noncomputable def c3629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3629t⟩
theorem c3629t_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629t.values = true := by
  decide +kernel
noncomputable def c3629 : VerifiedNonhalting4 := ⟨c3629M,
  GhostNGram.check_neverHalts c3629M c3629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3629t_closed)⟩
noncomputable def c3630M : Machine 4 := unpackMachine4 3757765277
noncomputable def c3630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c700c00c30300033031
noncomputable def c3630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfef0cfc3e0008c0230f8cfe
noncomputable def c3630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3630tl c3630tr
noncomputable def c3630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3630t⟩
theorem c3630tl_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630tl.values = true := by
  decide +kernel
theorem c3630tr_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630tr.values = true := by
  decide +kernel
theorem c3630t_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3630tl c3630tr (by decide +kernel) c3630tl_closed c3630tr_closed
noncomputable def c3630 : VerifiedNonhalting4 := ⟨c3630M,
  GhostNGram.check_neverHalts c3630M c3630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3630t_closed)⟩
noncomputable def c3631M : Machine 4 := unpackMachine4 3757765377
noncomputable def c3631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00bc031003c40002f0030300c000c0000c30030c031
noncomputable def c3631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f0c0ccf0330c03c00fe3c008003e0c0f830fe
noncomputable def c3631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3631tl c3631tr
noncomputable def c3631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0xf0fc300), c3631t⟩
theorem c3631tl_closed : every (GhostNGram.checkLocal c3631M c3631S 2) c3631tl.values = true := by
  decide +kernel
theorem c3631tr_closed : every (GhostNGram.checkLocal c3631M c3631S 2) c3631tr.values = true := by
  decide +kernel
theorem c3631t_closed : every (GhostNGram.checkLocal c3631M c3631S 2) c3631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3631tl c3631tr (by decide +kernel) c3631tl_closed c3631tr_closed
noncomputable def c3631 : VerifiedNonhalting4 := ⟨c3631M,
  GhostNGram.check_neverHalts c3631M c3631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3631t_closed)⟩
noncomputable def c3632M : Machine 4 := unpackMachine4 3757765397
noncomputable def c3632t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f0c0f830fe3c0cc00f1000c3c00cf00c73002
noncomputable def c3632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3f00), c3632t⟩
theorem c3632t_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632t.values = true := by
  decide +kernel
noncomputable def c3632 : VerifiedNonhalting4 := ⟨c3632M,
  GhostNGram.check_neverHalts c3632M c3632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3632t_closed)⟩
noncomputable def c3633M : Machine 4 := unpackMachine4 3757765557
noncomputable def c3633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3fbc33f0f8c0230f8cfe33c40f1c3c703c00c003cc0c7cf1
noncomputable def c3633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3633t⟩
theorem c3633t_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633t.values = true := by
  decide +kernel
noncomputable def c3633 : VerifiedNonhalting4 := ⟨c3633M,
  GhostNGram.check_neverHalts c3633M c3633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3633t_closed)⟩
noncomputable def c3634M : Machine 4 := unpackMachine4 3757765577
noncomputable def c3634tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800058e00011f66659d3700d1af90000000ca0413700d1af9df0a0000c0a6ea9a3ecec2ef80000a06bbe000689400000000600bbe0006894000a68fb3b2bbe0000281
noncomputable def c3634tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2668f9d9e6e99a3e767755a0002e6c05d8000e277576000397c05d80d1f7275760347dc813747d99d69baa005f6da6ea80066c674dd1f667580558000483
noncomputable def c3634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671129006) c3634tl c3634tr
noncomputable def c3634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x347c03440030000), (unpackWindows 11 3 5 0x15df0bbe3abb017737566e9801374dc09b80028000), c3634t⟩
theorem c3634tl_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634tl.values = true := by
  decide +kernel
theorem c3634tr_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634tr.values = true := by
  decide +kernel
theorem c3634t_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671129006) c3634tl c3634tr (by decide +kernel) c3634tl_closed c3634tr_closed
noncomputable def c3634 : VerifiedNonhalting4 := ⟨c3634M,
  GhostNGram.check_neverHalts c3634M c3634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3634t_closed)⟩
noncomputable def c3635M : Machine 4 := unpackMachine4 3758621217
noncomputable def c3635tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58be4c7d0016237bdf20058b1ef7c80162f7bdf20058806f7c8000000006030538000180bee2000df20058c98f7c8
noncomputable def c3635tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe0a000e4740003df261500012651854b7c00726150000000ca040003e4c2810000ca30a0400031f2615
noncomputable def c3635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789200241281) c3635tll c3635tlr
noncomputable def c3635trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe0a0000e0805b8e4cde1016e37c99b4002bdef945000b263e5140028def945000ac7be514002be4ca5d
noncomputable def c3635trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16e000309c002c9948b20156000120c002b1f28b2000a0026eb8b7d80728b2000a37ca2c8002bdf28b2
noncomputable def c3635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c3635trl c3635trr
noncomputable def c3635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789603350853) c3635tl c3635tr
noncomputable def c3635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x49947be4c7c86f900727bdec7bc6f7c98f00def9300018000), (unpackWindows 6 3 5 0xb7d96f8016f7c140028000), c3635t⟩
theorem c3635tll_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635tll.values = true := by
  decide +kernel
theorem c3635tlr_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635tlr.values = true := by
  decide +kernel
theorem c3635tl_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789200241281) c3635tll c3635tlr (by decide +kernel) c3635tll_closed c3635tlr_closed
theorem c3635trl_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635trl.values = true := by
  decide +kernel
theorem c3635trr_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635trr.values = true := by
  decide +kernel
theorem c3635tr_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c3635trl c3635trr (by decide +kernel) c3635trl_closed c3635trr_closed
theorem c3635t_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789603350853) c3635tl c3635tr (by decide +kernel) c3635tl_closed c3635tr_closed
noncomputable def c3635 : VerifiedNonhalting4 := ⟨c3635M,
  GhostNGram.check_neverHalts c3635M c3635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3635t_closed)⟩
noncomputable def c3636M : Machine 4 := unpackMachine4 3758629217
noncomputable def c3636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33eccfbc32f334c3230fb0f1c03703100c3c3003c4ccd
noncomputable def c3636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf3f0cccf3f03f3fe3ffbcfefcf8cfe0ffbffe
noncomputable def c3636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3636tl c3636tr
noncomputable def c3636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3636t⟩
theorem c3636tl_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tl.values = true := by
  decide +kernel
theorem c3636tr_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tr.values = true := by
  decide +kernel
theorem c3636t_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3636tl c3636tr (by decide +kernel) c3636tl_closed c3636tr_closed
noncomputable def c3636 : VerifiedNonhalting4 := ⟨c3636M,
  GhostNGram.check_neverHalts c3636M c3636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3636t_closed)⟩
noncomputable def c3637M : Machine 4 := unpackMachine4 3758637217
noncomputable def c3637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340f100c3c30c0c70f1
noncomputable def c3637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0f33fbcfef0cc30f
noncomputable def c3637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3637tl c3637tr
noncomputable def c3637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3637t⟩
theorem c3637tl_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637tl.values = true := by
  decide +kernel
theorem c3637tr_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637tr.values = true := by
  decide +kernel
theorem c3637t_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3637tl c3637tr (by decide +kernel) c3637tl_closed c3637tr_closed
noncomputable def c3637 : VerifiedNonhalting4 := ⟨c3637M,
  GhostNGram.check_neverHalts c3637M c3637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3637t_closed)⟩
noncomputable def c3638M : Machine 4 := unpackMachine4 3758701217
noncomputable def c3638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c3638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff0ccffefffbc0f33f8c3ef0fbffdcff4ffd30cbcfe
noncomputable def c3638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3638tl c3638tr
noncomputable def c3638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3638t⟩
theorem c3638tl_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638tl.values = true := by
  decide +kernel
theorem c3638tr_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638tr.values = true := by
  decide +kernel
theorem c3638t_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3638tl c3638tr (by decide +kernel) c3638tl_closed c3638tr_closed
noncomputable def c3638 : VerifiedNonhalting4 := ⟨c3638M,
  GhostNGram.check_neverHalts c3638M c3638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3638t_closed)⟩
noncomputable def c3639M : Machine 4 := unpackMachine4 3759365397
noncomputable def c3639t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc3cf3333c03f3cfecc3f83cfe3c0cf303ecc0c8303e003c40030f0333c031f03c430fe
noncomputable def c3639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c3639t⟩
theorem c3639t_closed : every (GhostNGram.checkLocal c3639M c3639S 2) c3639t.values = true := by
  decide +kernel
noncomputable def c3639 : VerifiedNonhalting4 := ⟨c3639M,
  GhostNGram.check_neverHalts c3639M c3639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3639t_closed)⟩
noncomputable def c3640M : Machine 4 := unpackMachine4 3759365557
noncomputable def c3640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef0ccc3effc4c3233fb3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c3640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3640t⟩
theorem c3640t_closed : every (GhostNGram.checkLocal c3640M c3640S 1) c3640t.values = true := by
  decide +kernel
noncomputable def c3640 : VerifiedNonhalting4 := ⟨c3640M,
  GhostNGram.check_neverHalts c3640M c3640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3640t_closed)⟩
noncomputable def c3641M : Machine 4 := unpackMachine4 3759893217
noncomputable def c3641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cf1f3c40f100c3030c0c70f1
noncomputable def c3641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc0f033fcfe30fbc3e33fbc33
noncomputable def c3641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3641tl c3641tr
noncomputable def c3641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3641t⟩
theorem c3641tl_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641tl.values = true := by
  decide +kernel
theorem c3641tr_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641tr.values = true := by
  decide +kernel
theorem c3641t_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3641tl c3641tr (by decide +kernel) c3641tl_closed c3641tr_closed
noncomputable def c3641 : VerifiedNonhalting4 := ⟨c3641M,
  GhostNGram.check_neverHalts c3641M c3641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3641t_closed)⟩
noncomputable def c3642M : Machine 4 := unpackMachine4 3759973217
noncomputable def c3642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c3642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cff0cfc0f033ccfe00f4c3230fbcfe
noncomputable def c3642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3642tl c3642tr
noncomputable def c3642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3642t⟩
theorem c3642tl_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tl.values = true := by
  decide +kernel
theorem c3642tr_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tr.values = true := by
  decide +kernel
theorem c3642t_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3642tl c3642tr (by decide +kernel) c3642tl_closed c3642tr_closed
noncomputable def c3642 : VerifiedNonhalting4 := ⟨c3642M,
  GhostNGram.check_neverHalts c3642M c3642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3642t_closed)⟩
noncomputable def c3643M : Machine 4 := unpackMachine4 5037837217
noncomputable def c3643tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333303ccc0c330f0cc033303c0c3f030000c03030cc0c00330
noncomputable def c3643tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33400cd30337c0cdcf3c4fcf1003c40cf10f3c7fcf1
noncomputable def c3643tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c3643tlll c3643tllr
noncomputable def c3643tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00200308fccdff334c002f33343ccdfc3340ccd333373ccd
noncomputable def c3643tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ef0cf8c03ef00f8303ec3308ccc23030bc0c20330bccc2
noncomputable def c3643tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c3643tlrl c3643tlrr
noncomputable def c3643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c3643tll c3643tlr
noncomputable def c3643trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfecf3f80cfe333fbccfef03f830fe3ccfbf33e303fb30fe
noncomputable def c3643trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330cccff3fecc0ccf0330cffb33feff3f8c3fef0ff8f3fe
noncomputable def c3643trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c3643trll c3643trlr
noncomputable def c3643trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f00c3cfcf3ff3cf300f3c3cff0f33cccff333cc3cf3cf3
noncomputable def c3643trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccfff33cf0cffc33f3ccf3cc3ff30ff0c3c330fccc3f30cf
noncomputable def c3643trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c3643trrl c3643trrr
noncomputable def c3643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c3643trl c3643trr
noncomputable def c3643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3643tl c3643tr
noncomputable def c3643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3643t⟩
theorem c3643tlll_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643tlll.values = true := by
  decide +kernel
theorem c3643tllr_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643tllr.values = true := by
  decide +kernel
theorem c3643tll_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c3643tlll c3643tllr (by decide +kernel) c3643tlll_closed c3643tllr_closed
theorem c3643tlrl_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643tlrl.values = true := by
  decide +kernel
theorem c3643tlrr_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643tlrr.values = true := by
  decide +kernel
theorem c3643tlr_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c3643tlrl c3643tlrr (by decide +kernel) c3643tlrl_closed c3643tlrr_closed
theorem c3643tl_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c3643tll c3643tlr (by decide +kernel) c3643tll_closed c3643tlr_closed
theorem c3643trll_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643trll.values = true := by
  decide +kernel
theorem c3643trlr_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643trlr.values = true := by
  decide +kernel
theorem c3643trl_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c3643trll c3643trlr (by decide +kernel) c3643trll_closed c3643trlr_closed
theorem c3643trrl_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643trrl.values = true := by
  decide +kernel
theorem c3643trrr_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643trrr.values = true := by
  decide +kernel
theorem c3643trr_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c3643trrl c3643trrr (by decide +kernel) c3643trrl_closed c3643trrr_closed
theorem c3643tr_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c3643trl c3643trr (by decide +kernel) c3643trl_closed c3643trr_closed
theorem c3643t_closed : every (GhostNGram.checkLocal c3643M c3643S 2) c3643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3643tl c3643tr (by decide +kernel) c3643tl_closed c3643tr_closed
noncomputable def c3643 : VerifiedNonhalting4 := ⟨c3643M,
  GhostNGram.check_neverHalts c3643M c3643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3643t_closed)⟩
noncomputable def c3644M : Machine 4 := unpackMachine4 5037917217
noncomputable def c3644tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x79d4801a165b456de0000060279b7805216514000e0148594515b780521651400050068596d0000000031404015b0001a1787526c000685e00391000521300000000000c000000663183006de44001484c000008c60c501
noncomputable def c3644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x15b7805214599e6de0148516615b7801a14599e44c000014520003801a14599e6de0068516679d4800176cb9e44c0000141a0001400096cb8000566318b0e0000216631808000500000b0e391300000506800056635db2e
noncomputable def c3644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 324209901307394) c3644tll c3644tlr
noncomputable def c3644trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x56c0000789c00005216633b7522c00005c6c014b00000903000006859385c014b8598d71b15b7868597639e75200018b8679d4800142e1856de8598db7615b7a16636db9e6de8598db6e79b7a16636dd856de52165d8e
noncomputable def c3644trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x56d48597a3db79b52165e8f0056c68597a3db79100018c876de440014321db79b1a165e8f6de6d48598dedb79d014852670056d48598dec015b8598de5f7522c00005d4dd49b00001e5f6de7401a1499c039100018c87
noncomputable def c3644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 483360352133963) c3644trl c3644trr
noncomputable def c3644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23716223854) c3644tl c3644tr
noncomputable def c3644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x216630148401a15216468590005198c6000180000), (unpackWindows 12 3 6 0x79b7856de6de75b79b7526c015b79d49b79100e44000e000140000), c3644t⟩
theorem c3644tll_closed : every (GhostNGram.checkLocal c3644M c3644S 2) c3644tll.values = true := by
  decide +kernel
theorem c3644tlr_closed : every (GhostNGram.checkLocal c3644M c3644S 2) c3644tlr.values = true := by
  decide +kernel
theorem c3644tl_closed : every (GhostNGram.checkLocal c3644M c3644S 2) c3644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 324209901307394) c3644tll c3644tlr (by decide +kernel) c3644tll_closed c3644tlr_closed
theorem c3644trl_closed : every (GhostNGram.checkLocal c3644M c3644S 2) c3644trl.values = true := by
  decide +kernel
theorem c3644trr_closed : every (GhostNGram.checkLocal c3644M c3644S 2) c3644trr.values = true := by
  decide +kernel
theorem c3644tr_closed : every (GhostNGram.checkLocal c3644M c3644S 2) c3644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 483360352133963) c3644trl c3644trr (by decide +kernel) c3644trl_closed c3644trr_closed
theorem c3644t_closed : every (GhostNGram.checkLocal c3644M c3644S 2) c3644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23716223854) c3644tl c3644tr (by decide +kernel) c3644tl_closed c3644tr_closed
noncomputable def c3644 : VerifiedNonhalting4 := ⟨c3644M,
  GhostNGram.check_neverHalts c3644M c3644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3644t_closed)⟩
noncomputable def c3645M : Machine 4 := unpackMachine4 5038629217
noncomputable def c3645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f340f1c3c40cdf3c0ff000c0c3033c3ff0
noncomputable def c3645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf32c0f8c3e0ccb3323f37fcdc0c8f32
noncomputable def c3645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3645tll c3645tlr
noncomputable def c3645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe30cc3fecff8ffec3f8cfe3cfbf3e03fbcfe
noncomputable def c3645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffccc0f33cfcf33fcfc0f
noncomputable def c3645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3645trl c3645trr
noncomputable def c3645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c3645tl c3645tr
noncomputable def c3645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3645t⟩
theorem c3645tll_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645tll.values = true := by
  decide +kernel
theorem c3645tlr_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645tlr.values = true := by
  decide +kernel
theorem c3645tl_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3645tll c3645tlr (by decide +kernel) c3645tll_closed c3645tlr_closed
theorem c3645trl_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645trl.values = true := by
  decide +kernel
theorem c3645trr_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645trr.values = true := by
  decide +kernel
theorem c3645tr_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3645trl c3645trr (by decide +kernel) c3645trl_closed c3645trr_closed
theorem c3645t_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c3645tl c3645tr (by decide +kernel) c3645tl_closed c3645tr_closed
noncomputable def c3645 : VerifiedNonhalting4 := ⟨c3645M,
  GhostNGram.check_neverHalts c3645M c3645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3645t_closed)⟩
noncomputable def c3646M : Machine 4 := unpackMachine4 5038701217
noncomputable def c3646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef0ccc3ec3f703233fbff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c3646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3646t⟩
theorem c3646t_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646t.values = true := by
  decide +kernel
noncomputable def c3646 : VerifiedNonhalting4 := ⟨c3646M,
  GhostNGram.check_neverHalts c3646M c3646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3646t_closed)⟩
noncomputable def c3647M : Machine 4 := unpackMachine4 5038717217
noncomputable def c3647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fe03ffbc0fe0c0f8c0fe0c3fbc0fd300c800f1000c33030303f7c032
noncomputable def c3647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3cf3cfcc03cf00f0cf3c33f3ccfcf3ffef3ff83ffe3c0ccf3f3
noncomputable def c3647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c3647tl c3647tr
noncomputable def c3647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c3647t⟩
theorem c3647tl_closed : every (GhostNGram.checkLocal c3647M c3647S 2) c3647tl.values = true := by
  decide +kernel
theorem c3647tr_closed : every (GhostNGram.checkLocal c3647M c3647S 2) c3647tr.values = true := by
  decide +kernel
theorem c3647t_closed : every (GhostNGram.checkLocal c3647M c3647S 2) c3647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c3647tl c3647tr (by decide +kernel) c3647tl_closed c3647tr_closed
noncomputable def c3647 : VerifiedNonhalting4 := ⟨c3647M,
  GhostNGram.check_neverHalts c3647M c3647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3647t_closed)⟩
noncomputable def c3648M : Machine 4 := unpackMachine4 5039437217
noncomputable def c3648tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff033fc3cff00ffc3f0f000fc330f0000c030f03c3c00ff0
noncomputable def c3648tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf34f3cd30f37c3cd0cf34fff1fffc43ff1003c40ff1cffc403cd
noncomputable def c3648tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c3648tlll c3648tllr
noncomputable def c3648tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2300cbc032033cb3fcd3ff37cfcd03f34cfcd0ff37ffcd
noncomputable def c3648tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3e303fbc03e0c0f8cf3e33fcbcff2f0fc80ff2c3fc8c03e
noncomputable def c3648tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c3648tlrl c3648tlrr
noncomputable def c3648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c3648tll c3648tlr
noncomputable def c3648trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff833fe3f3fbfcfe30ffbccfe0f3f80cfe0c3fb30fe333fb3cfe
noncomputable def c3648trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33cfccf30333c0cc0f330fff8fffefcff8cffef3ffbfffe
noncomputable def c3648trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c3648trll c3648trlr
noncomputable def c3648trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc3fff0ff3c3c3f0fcfc3cf00f03c3f3ff3ffccf33f3cc03ccf0f
noncomputable def c3648trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3cf3cffcf3f3fcf3f33ffccf3c33ff0cfcf33f33cf
noncomputable def c3648trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209103) c3648trrl c3648trrr
noncomputable def c3648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c3648trl c3648trr
noncomputable def c3648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c3648tl c3648tr
noncomputable def c3648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c3648t⟩
theorem c3648tlll_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tlll.values = true := by
  decide +kernel
theorem c3648tllr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tllr.values = true := by
  decide +kernel
theorem c3648tll_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c3648tlll c3648tllr (by decide +kernel) c3648tlll_closed c3648tllr_closed
theorem c3648tlrl_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tlrl.values = true := by
  decide +kernel
theorem c3648tlrr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tlrr.values = true := by
  decide +kernel
theorem c3648tlr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c3648tlrl c3648tlrr (by decide +kernel) c3648tlrl_closed c3648tlrr_closed
theorem c3648tl_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c3648tll c3648tlr (by decide +kernel) c3648tll_closed c3648tlr_closed
theorem c3648trll_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648trll.values = true := by
  decide +kernel
theorem c3648trlr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648trlr.values = true := by
  decide +kernel
theorem c3648trl_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c3648trll c3648trlr (by decide +kernel) c3648trll_closed c3648trlr_closed
theorem c3648trrl_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648trrl.values = true := by
  decide +kernel
theorem c3648trrr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648trrr.values = true := by
  decide +kernel
theorem c3648trr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209103) c3648trrl c3648trrr (by decide +kernel) c3648trrl_closed c3648trrr_closed
theorem c3648tr_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c3648trl c3648trr (by decide +kernel) c3648trl_closed c3648trr_closed
theorem c3648t_closed : every (GhostNGram.checkLocal c3648M c3648S 2) c3648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c3648tl c3648tr (by decide +kernel) c3648tl_closed c3648tr_closed
noncomputable def c3648 : VerifiedNonhalting4 := ⟨c3648M,
  GhostNGram.check_neverHalts c3648M c3648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3648t_closed)⟩
noncomputable def c3649M : Machine 4 := unpackMachine4 5039517217
noncomputable def c3649tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc5f1baf6f180076ebdbc675f1baf6f1b116000099e000a0001639d16000099e000a0026eb8b7c0000382745803eeb7711600fbadd0000000ca040000000180016e001f7822cb8007de0000a03eeb7597c0000382
noncomputable def c3649tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f8b9f75c77be22001d9bc0eb9f75c77be227dd7ace2cb8000c2703a27dd7acc0e8800766f00007dd5c5c05580004838b26000120dd7c00fb8d6c4580026f3800700fb8d6c5f003ee35805b8000c27
noncomputable def c3649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1998770445262) c3649tl c3649tr
noncomputable def c3649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f67dd40038000), (unpackWindows 13 3 5 0x62f875f17c5c0ebc597016f7c440e8800ec458e8b00028000), c3649t⟩
theorem c3649tl_closed : every (GhostNGram.checkLocal c3649M c3649S 2) c3649tl.values = true := by
  decide +kernel
theorem c3649tr_closed : every (GhostNGram.checkLocal c3649M c3649S 2) c3649tr.values = true := by
  decide +kernel
theorem c3649t_closed : every (GhostNGram.checkLocal c3649M c3649S 2) c3649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1998770445262) c3649tl c3649tr (by decide +kernel) c3649tl_closed c3649tr_closed
noncomputable def c3649 : VerifiedNonhalting4 := ⟨c3649M,
  GhostNGram.check_neverHalts c3649M c3649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3649t_closed)⟩
noncomputable def c3650M : Machine 4 := unpackMachine4 6317765237
noncomputable def c3650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fc300f10fc430c00c00f0c3c0f0c
noncomputable def c3650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cccfe330bcc230fbcfe
noncomputable def c3650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3650tl c3650tr
noncomputable def c3650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3650t⟩
theorem c3650tl_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tl.values = true := by
  decide +kernel
theorem c3650tr_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tr.values = true := by
  decide +kernel
theorem c3650t_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3650tl c3650tr (by decide +kernel) c3650tl_closed c3650tr_closed
noncomputable def c3650 : VerifiedNonhalting4 := ⟨c3650M,
  GhostNGram.check_neverHalts c3650M c3650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3650t_closed)⟩
noncomputable def c3651M : Machine 4 := unpackMachine4 6317765257
noncomputable def c3651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0cfc3333fbcc230fbcfec3c7f0c03c730c00c030c3c30cc2
noncomputable def c3651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3651t⟩
theorem c3651t_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651t.values = true := by
  decide +kernel
noncomputable def c3651 : VerifiedNonhalting4 := ⟨c3651M,
  GhostNGram.check_neverHalts c3651M c3651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3651t_closed)⟩
noncomputable def c3652M : Machine 4 := unpackMachine4 6317765337
noncomputable def c3652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fbc0330f0f8ffc20c0f830fe3f30800f13c308330c000c00c0c0fc30f3c2
noncomputable def c3652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3cff0f3c03fc3f3f3fccfc0ff03cfcf333fccfc333f30ccfc333cccfccf3
noncomputable def c3652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c3652tl c3652tr
noncomputable def c3652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3652t⟩
theorem c3652tl_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tl.values = true := by
  decide +kernel
theorem c3652tr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tr.values = true := by
  decide +kernel
theorem c3652t_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c3652tl c3652tr (by decide +kernel) c3652tl_closed c3652tr_closed
noncomputable def c3652 : VerifiedNonhalting4 := ⟨c3652M,
  GhostNGram.check_neverHalts c3652M c3652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3652t_closed)⟩
noncomputable def c3653M : Machine 4 := unpackMachine4 6317765377
noncomputable def c3653tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf08f0c23f30833c20fc3000f1000c0330c03c300c02
noncomputable def c3653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30cc3cfef00ccf0330f0f830fe3ff08303e030f80cfe
noncomputable def c3653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c3653tll c3653tlr
noncomputable def c3653trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33ccc0f3f03ccccf3f3ccc3f33f0ccc33333ccccff33
noncomputable def c3653trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0cc3cf30f0fc3cf00ff0fcccff3f3fccfc0f
noncomputable def c3653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c3653trl c3653trr
noncomputable def c3653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c3653tl c3653tr
noncomputable def c3653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3653t⟩
theorem c3653tll_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tll.values = true := by
  decide +kernel
theorem c3653tlr_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tlr.values = true := by
  decide +kernel
theorem c3653tl_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c3653tll c3653tlr (by decide +kernel) c3653tll_closed c3653tlr_closed
theorem c3653trl_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653trl.values = true := by
  decide +kernel
theorem c3653trr_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653trr.values = true := by
  decide +kernel
theorem c3653tr_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c3653trl c3653trr (by decide +kernel) c3653trl_closed c3653trr_closed
theorem c3653t_closed : every (GhostNGram.checkLocal c3653M c3653S 2) c3653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c3653tl c3653tr (by decide +kernel) c3653tl_closed c3653tr_closed
noncomputable def c3653 : VerifiedNonhalting4 := ⟨c3653M,
  GhostNGram.check_neverHalts c3653M c3653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3653t_closed)⟩
noncomputable def c3654M : Machine 4 := unpackMachine4 6317765457
noncomputable def c3654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033f0cccfe30fbc3ef3f8cc233c7cf1fcf00300cf0f3c03c7cc2
noncomputable def c3654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3654t⟩
theorem c3654t_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654t.values = true := by
  decide +kernel
noncomputable def c3654 : VerifiedNonhalting4 := ⟨c3654M,
  GhostNGram.check_neverHalts c3654M c3654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3654t_closed)⟩
noncomputable def c3655M : Machine 4 := unpackMachine4 6317765477
noncomputable def c3655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fcfe30f8cfec0cc0f13308f3c00c033cfcf3cc2
noncomputable def c3655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3655t⟩
theorem c3655t_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655t.values = true := by
  decide +kernel
noncomputable def c3655 : VerifiedNonhalting4 := ⟨c3655M,
  GhostNGram.check_neverHalts c3655M c3655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3655t_closed)⟩
noncomputable def c3656M : Machine 4 := unpackMachine4 6318565337
noncomputable def c3656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fcfe30f8cfec0cc0f133c8c0c00c000cf033cf2
noncomputable def c3656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3656t⟩
theorem c3656t_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656t.values = true := by
  decide +kernel
noncomputable def c3656 : VerifiedNonhalting4 := ⟨c3656M,
  GhostNGram.check_neverHalts c3656M c3656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3656t_closed)⟩
noncomputable def c3657M : Machine 4 := unpackMachine4 6319365237
noncomputable def c3657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cf30fccff330cc00c000c03303cc
noncomputable def c3657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cccfe33cbcf230fbcfe
noncomputable def c3657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3657tl c3657tr
noncomputable def c3657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3657t⟩
theorem c3657tl_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657tl.values = true := by
  decide +kernel
theorem c3657tr_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657tr.values = true := by
  decide +kernel
theorem c3657t_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3657tl c3657tr (by decide +kernel) c3657tl_closed c3657tr_closed
noncomputable def c3657 : VerifiedNonhalting4 := ⟨c3657M,
  GhostNGram.check_neverHalts c3657M c3657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3657t_closed)⟩
noncomputable def c3658M : Machine 4 := unpackMachine4 6319365277
noncomputable def c3658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c70f133c8fcc00c03cccf33fcc
noncomputable def c3658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fcfe03fb0fe33fb033
noncomputable def c3658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3658tl c3658tr
noncomputable def c3658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3658t⟩
theorem c3658tl_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658tl.values = true := by
  decide +kernel
theorem c3658tr_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658tr.values = true := by
  decide +kernel
theorem c3658t_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3658tl c3658tr (by decide +kernel) c3658tl_closed c3658tr_closed
noncomputable def c3658 : VerifiedNonhalting4 := ⟨c3658M,
  GhostNGram.check_neverHalts c3658M c3658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3658t_closed)⟩
noncomputable def c3659M : Machine 4 := unpackMachine4 6319365337
noncomputable def c3659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f830fe3f3c8fff20c0f83fcc003c40f0c000c00c300cf30f0f2
noncomputable def c3659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0f3fc3fc3f3f3fccf00f3f0cfcf33f00ccf033f30ccff33
noncomputable def c3659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c3659tl c3659tr
noncomputable def c3659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3659t⟩
theorem c3659tl_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659tl.values = true := by
  decide +kernel
theorem c3659tr_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659tr.values = true := by
  decide +kernel
theorem c3659t_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c3659tl c3659tr (by decide +kernel) c3659tl_closed c3659tr_closed
noncomputable def c3659 : VerifiedNonhalting4 := ⟨c3659M,
  GhostNGram.check_neverHalts c3659M c3659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3659t_closed)⟩
noncomputable def c3660M : Machine 4 := unpackMachine4 6319365477
noncomputable def c3660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fcfe30f8cfec0cc0f133c8ffc00c03fcfff3cf2
noncomputable def c3660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3660t⟩
theorem c3660t_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660t.values = true := by
  decide +kernel
noncomputable def c3660 : VerifiedNonhalting4 := ⟨c3660M,
  GhostNGram.check_neverHalts c3660M c3660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3660t_closed)⟩
noncomputable def c3661M : Machine 4 := unpackMachine4 8877445277
noncomputable def c3661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c4cf1f3c7c0c00c303030300f1
noncomputable def c3661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cfc33003ccfec308c3ef0fbcfe
noncomputable def c3661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c3661tl c3661tr
noncomputable def c3661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3661t⟩
theorem c3661tl_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tl.values = true := by
  decide +kernel
theorem c3661tr_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tr.values = true := by
  decide +kernel
theorem c3661t_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c3661tl c3661tr (by decide +kernel) c3661tl_closed c3661tr_closed
noncomputable def c3661 : VerifiedNonhalting4 := ⟨c3661M,
  GhostNGram.check_neverHalts c3661M c3661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3661t_closed)⟩
noncomputable def c3662M : Machine 4 := unpackMachine4 8878245277
noncomputable def c3662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80fec30b3020308c3ec0080f10008c0c00c000c3c30302
noncomputable def c3662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0ff33fc0ff3ccc0f3c3c3333cccc333ff8033f0cff33
noncomputable def c3662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3662tl c3662tr
noncomputable def c3662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3662t⟩
theorem c3662tl_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662tl.values = true := by
  decide +kernel
theorem c3662tr_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662tr.values = true := by
  decide +kernel
theorem c3662t_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3662tl c3662tr (by decide +kernel) c3662tl_closed c3662tr_closed
noncomputable def c3662 : VerifiedNonhalting4 := ⟨c3662M,
  GhostNGram.check_neverHalts c3662M c3662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3662t_closed)⟩
noncomputable def c3663M : Machine 4 := unpackMachine4 8879845277
noncomputable def c3663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fc0f333ccf30ffbc330fccc3e03c83f203c4030303030cc0c8cfe
noncomputable def c3663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3663t⟩
theorem c3663t_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663t.values = true := by
  decide +kernel
noncomputable def c3663 : VerifiedNonhalting4 := ⟨c3663M,
  GhostNGram.check_neverHalts c3663M c3663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3663t_closed)⟩
noncomputable def c3664M : Machine 4 := unpackMachine4 8877765297
noncomputable def c3664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff8c3e0f08fc23cf8f0c03c4c0c00c03300c30cc2
noncomputable def c3664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0fcfcfff3fc3f0f3f3cff33f0cf33303cc3f3
noncomputable def c3664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3664tl c3664tr
noncomputable def c3664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3664t⟩
theorem c3664tl_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664tl.values = true := by
  decide +kernel
theorem c3664tr_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664tr.values = true := by
  decide +kernel
theorem c3664t_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3664tl c3664tr (by decide +kernel) c3664tl_closed c3664tr_closed
noncomputable def c3664 : VerifiedNonhalting4 := ⟨c3664M,
  GhostNGram.check_neverHalts c3664M c3664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3664t_closed)⟩
noncomputable def c3665M : Machine 4 := unpackMachine4 8878245297
noncomputable def c3665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffec0ccc3e3cf8cfe03c4cc200c0c0c3c30fc2
noncomputable def c3665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f0c3ff0ff3cf3f3cccff33c3cfff3
noncomputable def c3665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3665tl c3665tr
noncomputable def c3665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3665t⟩
theorem c3665tl_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tl.values = true := by
  decide +kernel
theorem c3665tr_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tr.values = true := by
  decide +kernel
theorem c3665t_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3665tl c3665tr (by decide +kernel) c3665tl_closed c3665tr_closed
noncomputable def c3665 : VerifiedNonhalting4 := ⟨c3665M,
  GhostNGram.check_neverHalts c3665M c3665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3665t_closed)⟩
noncomputable def c3666M : Machine 4 := unpackMachine4 8879365297
noncomputable def c3666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffec0ccf3e3fc8c3e33f83cc03c4c0c00c03303c30cf2
noncomputable def c3666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffcffc3c0cff33f3f3ffcf0f3cccff33f3cfc0f
noncomputable def c3666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3666tl c3666tr
noncomputable def c3666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3666t⟩
theorem c3666tl_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666tl.values = true := by
  decide +kernel
theorem c3666tr_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666tr.values = true := by
  decide +kernel
theorem c3666t_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3666tl c3666tr (by decide +kernel) c3666tl_closed c3666tr_closed
noncomputable def c3666 : VerifiedNonhalting4 := ⟨c3666M,
  GhostNGram.check_neverHalts c3666M c3666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3666t_closed)⟩
noncomputable def c3667M : Machine 4 := unpackMachine4 8879845297
noncomputable def c3667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffb03330f8f3e33f80f133c8c0c00c03303c30ff2
noncomputable def c3667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3fc0ffc3fccff3cf3f3cccff33c3cfff3
noncomputable def c3667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3667tl c3667tr
noncomputable def c3667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3667t⟩
theorem c3667tl_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667tl.values = true := by
  decide +kernel
theorem c3667tr_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667tr.values = true := by
  decide +kernel
theorem c3667t_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3667tl c3667tr (by decide +kernel) c3667tl_closed c3667tr_closed
noncomputable def c3667 : VerifiedNonhalting4 := ⟨c3667M,
  GhostNGram.check_neverHalts c3667M c3667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3667t_closed)⟩
noncomputable def c3668M : Machine 4 := unpackMachine4 8876805337
noncomputable def c3668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef0cc0f100c000c3030c3e
noncomputable def c3668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3668t⟩
theorem c3668t_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668t.values = true := by
  decide +kernel
noncomputable def c3668 : VerifiedNonhalting4 := ⟨c3668M,
  GhostNGram.check_neverHalts c3668M c3668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3668t_closed)⟩
noncomputable def c3669M : Machine 4 := unpackMachine4 8876813357
noncomputable def c3669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef0cc00d00c0c0c03c4c3e
noncomputable def c3669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3669t⟩
theorem c3669t_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669t.values = true := by
  decide +kernel
noncomputable def c3669 : VerifiedNonhalting4 := ⟨c3669M,
  GhostNGram.check_neverHalts c3669M c3669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3669t_closed)⟩
noncomputable def c3670M : Machine 4 := unpackMachine4 8876853357
noncomputable def c3670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef0cc00d00c0c0c03c4c3e
noncomputable def c3670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3670t⟩
theorem c3670t_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670t.values = true := by
  decide +kernel
noncomputable def c3670 : VerifiedNonhalting4 := ⟨c3670M,
  GhostNGram.check_neverHalts c3670M c3670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3670t_closed)⟩
noncomputable def c3671M : Machine 4 := unpackMachine4 8876893357
noncomputable def c3671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e33fbc3303c403d00c0c3030300fd
noncomputable def c3671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3671t⟩
theorem c3671t_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671t.values = true := by
  decide +kernel
noncomputable def c3671 : VerifiedNonhalting4 := ⟨c3671M,
  GhostNGram.check_neverHalts c3671M c3671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3671t_closed)⟩
noncomputable def c3672M : Machine 4 := unpackMachine4 8876933357
noncomputable def c3672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e33fbc3303c43f100c00f0303003d
noncomputable def c3672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3672t⟩
theorem c3672t_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672t.values = true := by
  decide +kernel
noncomputable def c3672 : VerifiedNonhalting4 := ⟨c3672M,
  GhostNGram.check_neverHalts c3672M c3672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3672t_closed)⟩
noncomputable def c3673M : Machine 4 := unpackMachine4 8876941357
noncomputable def c3673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef0cc03d00c0c0c03c4c3e
noncomputable def c3673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3673t⟩
theorem c3673t_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673t.values = true := by
  decide +kernel
noncomputable def c3673 : VerifiedNonhalting4 := ⟨c3673M,
  GhostNGram.check_neverHalts c3673M c3673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3673t_closed)⟩
noncomputable def c3674M : Machine 4 := unpackMachine4 8877445377
noncomputable def c3674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc3333f8033f0ccc3e030803e03c40300030c0c00080fe
noncomputable def c3674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3674t⟩
theorem c3674t_closed : every (GhostNGram.checkLocal c3674M c3674S 1) c3674t.values = true := by
  decide +kernel
noncomputable def c3674 : VerifiedNonhalting4 := ⟨c3674M,
  GhostNGram.check_neverHalts c3674M c3674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3674t_closed)⟩
noncomputable def c3675M : Machine 4 := unpackMachine4 8877765377
noncomputable def c3675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc3303f8cfef0cc00200f8c0c00c000c03c4c3e
noncomputable def c3675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3675t⟩
theorem c3675t_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675t.values = true := by
  decide +kernel
noncomputable def c3675 : VerifiedNonhalting4 := ⟨c3675M,
  GhostNGram.check_neverHalts c3675M c3675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3675t_closed)⟩
noncomputable def c3676M : Machine 4 := unpackMachine4 8878245377
noncomputable def c3676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe00f8c3e3cf80f10008c0c00c000c3c300c2
noncomputable def c3676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3fccf303fc0f3c3cf33fccfc3300ccc330ccfcf3
noncomputable def c3676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3676tl c3676tr
noncomputable def c3676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3676t⟩
theorem c3676tl_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676tl.values = true := by
  decide +kernel
theorem c3676tr_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676tr.values = true := by
  decide +kernel
theorem c3676t_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3676tl c3676tr (by decide +kernel) c3676tl_closed c3676tr_closed
noncomputable def c3676 : VerifiedNonhalting4 := ⟨c3676M,
  GhostNGram.check_neverHalts c3676M c3676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3676t_closed)⟩
noncomputable def c3677M : Machine 4 := unpackMachine4 8879365377
noncomputable def c3677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0f33f8c3e03f8c3300c80f10fc400c00c00f0303003e
noncomputable def c3677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3677t⟩
theorem c3677t_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677t.values = true := by
  decide +kernel
noncomputable def c3677 : VerifiedNonhalting4 := ⟨c3677M,
  GhostNGram.check_neverHalts c3677M c3677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3677t_closed)⟩
noncomputable def c3678M : Machine 4 := unpackMachine4 8879525377
noncomputable def c3678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc3303f8cfef0cc03200f8c0c00c000c03c4c3e
noncomputable def c3678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3678t⟩
theorem c3678t_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678t.values = true := by
  decide +kernel
noncomputable def c3678 : VerifiedNonhalting4 := ⟨c3678M,
  GhostNGram.check_neverHalts c3678M c3678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3678t_closed)⟩
noncomputable def c3679M : Machine 4 := unpackMachine4 8879845377
noncomputable def c3679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c3f3303fc3333f8c3303ccc3e0fc803e03c40300030c0c00c80fe
noncomputable def c3679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3679t⟩
theorem c3679t_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679t.values = true := by
  decide +kernel
noncomputable def c3679 : VerifiedNonhalting4 := ⟨c3679M,
  GhostNGram.check_neverHalts c3679M c3679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3679t_closed)⟩
noncomputable def c3680M : Machine 4 := unpackMachine4 8876805397
noncomputable def c3680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33003cc3e00c0c0c03c4cfe
noncomputable def c3680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3680t⟩
theorem c3680t_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680t.values = true := by
  decide +kernel
noncomputable def c3680 : VerifiedNonhalting4 := ⟨c3680M,
  GhostNGram.check_neverHalts c3680M c3680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3680t_closed)⟩
noncomputable def c3681M : Machine 4 := unpackMachine4 8876877437
noncomputable def c3681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30f8f3c03c4ccdf3c3ff000c3c30fcc0c3c
noncomputable def c3681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f0c3ff0ffccfcf333f8ffef0cfff3
noncomputable def c3681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3681tl c3681tr
noncomputable def c3681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3681t⟩
theorem c3681tl_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tl.values = true := by
  decide +kernel
theorem c3681tr_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tr.values = true := by
  decide +kernel
theorem c3681t_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3681tl c3681tr (by decide +kernel) c3681tl_closed c3681tr_closed
noncomputable def c3681 : VerifiedNonhalting4 := ⟨c3681M,
  GhostNGram.check_neverHalts c3681M c3681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3681t_closed)⟩
noncomputable def c3682M : Machine 4 := unpackMachine4 8876957437
noncomputable def c3682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c3e3cf00f133f7cf0ffc033000c3c30fcc0c3c
noncomputable def c3682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c3682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3682tl c3682tr
noncomputable def c3682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3682t⟩
theorem c3682tl_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682tl.values = true := by
  decide +kernel
theorem c3682tr_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682tr.values = true := by
  decide +kernel
theorem c3682t_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3682tl c3682tr (by decide +kernel) c3682tl_closed c3682tr_closed
noncomputable def c3682 : VerifiedNonhalting4 := ⟨c3682M,
  GhostNGram.check_neverHalts c3682M c3682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3682t_closed)⟩
noncomputable def c3683M : Machine 4 := unpackMachine4 8878245457
noncomputable def c3683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3f8c3e33fbc3303c4c31f0c4c3c00c003cf0f3c02
noncomputable def c3683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3683t⟩
theorem c3683t_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683t.values = true := by
  decide +kernel
noncomputable def c3683 : VerifiedNonhalting4 := ⟨c3683M,
  GhostNGram.check_neverHalts c3683M c3683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3683t_closed)⟩
noncomputable def c3684M : Machine 4 := unpackMachine4 8879845457
noncomputable def c3684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcf3c3103c433c00c0c3cf0f0f3c
noncomputable def c3684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333ccfef0c8c3ef0fbcfe
noncomputable def c3684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3684tl c3684tr
noncomputable def c3684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3684t⟩
theorem c3684tl_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684tl.values = true := by
  decide +kernel
theorem c3684tr_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684tr.values = true := by
  decide +kernel
theorem c3684t_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3684tl c3684tr (by decide +kernel) c3684tl_closed c3684tr_closed
noncomputable def c3684 : VerifiedNonhalting4 := ⟨c3684M,
  GhostNGram.check_neverHalts c3684M c3684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3684t_closed)⟩
noncomputable def c3685M : Machine 4 := unpackMachine4 8878245477
noncomputable def c3685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33fbc33003cc02f008c3c00c003c03c4c3e
noncomputable def c3685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3685t⟩
theorem c3685t_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685t.values = true := by
  decide +kernel
noncomputable def c3685 : VerifiedNonhalting4 := ⟨c3685M,
  GhostNGram.check_neverHalts c3685M c3685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3685t_closed)⟩
noncomputable def c3686M : Machine 4 := unpackMachine4 8879845477
noncomputable def c3686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fbcf2fcc8cf23fc8f3c03c4c3c00c03300cf3c32
noncomputable def c3686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3fcf3ffcfc3333f8ffefccfc0f
noncomputable def c3686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3686tl c3686tr
noncomputable def c3686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3686t⟩
theorem c3686tl_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686tl.values = true := by
  decide +kernel
theorem c3686tr_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686tr.values = true := by
  decide +kernel
theorem c3686t_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3686tl c3686tr (by decide +kernel) c3686tl_closed c3686tr_closed
noncomputable def c3686 : VerifiedNonhalting4 := ⟨c3686M,
  GhostNGram.check_neverHalts c3686M c3686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3686t_closed)⟩
noncomputable def c3687M : Machine 4 := unpackMachine4 8876805537
noncomputable def c3687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e03c43f130f8f3c00c03f030f00fc
noncomputable def c3687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf33ffbc33fccfff3
noncomputable def c3687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3687tl c3687tr
noncomputable def c3687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3687t⟩
theorem c3687tl_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tl.values = true := by
  decide +kernel
theorem c3687tr_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tr.values = true := by
  decide +kernel
theorem c3687t_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3687tl c3687tr (by decide +kernel) c3687tl_closed c3687tr_closed
noncomputable def c3687 : VerifiedNonhalting4 := ⟨c3687M,
  GhostNGram.check_neverHalts c3687M c3687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3687t_closed)⟩
noncomputable def c3688M : Machine 4 := unpackMachine4 8877445577
noncomputable def c3688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33fbc33003c0c230f8c3c00c003c03c40fe
noncomputable def c3688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3688t⟩
theorem c3688t_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688t.values = true := by
  decide +kernel
noncomputable def c3688 : VerifiedNonhalting4 := ⟨c3688M,
  GhostNGram.check_neverHalts c3688M c3688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3688t_closed)⟩
noncomputable def c3689M : Machine 4 := unpackMachine4 8877765577
noncomputable def c3689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f80c230f8f3e30f0f3c00c033000f00f1
noncomputable def c3689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3fcf33ffbc33fcccc0f
noncomputable def c3689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3689tl c3689tr
noncomputable def c3689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3689t⟩
theorem c3689tl_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tl.values = true := by
  decide +kernel
theorem c3689tr_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tr.values = true := by
  decide +kernel
theorem c3689t_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3689tl c3689tr (by decide +kernel) c3689tl_closed c3689tr_closed
noncomputable def c3689 : VerifiedNonhalting4 := ⟨c3689M,
  GhostNGram.check_neverHalts c3689M c3689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3689t_closed)⟩
noncomputable def c3690M : Machine 4 := unpackMachine4 8878245577
noncomputable def c3690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c3e3cf80fe3cf00f100c003c30f00c2
noncomputable def c3690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3fcf3f0cc333fcccc0f
noncomputable def c3690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3690tl c3690tr
noncomputable def c3690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3690t⟩
theorem c3690tl_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690tl.values = true := by
  decide +kernel
theorem c3690tr_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690tr.values = true := by
  decide +kernel
theorem c3690t_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3690tl c3690tr (by decide +kernel) c3690tl_closed c3690tr_closed
noncomputable def c3690 : VerifiedNonhalting4 := ⟨c3690M,
  GhostNGram.check_neverHalts c3690M c3690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3690t_closed)⟩
noncomputable def c3691M : Machine 4 := unpackMachine4 8879365577
noncomputable def c3691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03f83f103c8c3e30f0f3c00c03f000f00f1
noncomputable def c3691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff3cfff33ffbc33fcccc0f
noncomputable def c3691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3691tl c3691tr
noncomputable def c3691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3691t⟩
theorem c3691tl_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691tl.values = true := by
  decide +kernel
theorem c3691tr_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691tr.values = true := by
  decide +kernel
theorem c3691t_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3691tl c3691tr (by decide +kernel) c3691tl_closed c3691tr_closed
noncomputable def c3691 : VerifiedNonhalting4 := ⟨c3691M,
  GhostNGram.check_neverHalts c3691M c3691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3691t_closed)⟩
noncomputable def c3692M : Machine 4 := unpackMachine4 8879525577
noncomputable def c3692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f8cfef0cc3f103c8c3c00c003c03c4c3e
noncomputable def c3692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3692t⟩
theorem c3692t_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692t.values = true := by
  decide +kernel
noncomputable def c3692 : VerifiedNonhalting4 := ⟨c3692M,
  GhostNGram.check_neverHalts c3692M c3692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3692t_closed)⟩
noncomputable def c3693M : Machine 4 := unpackMachine4 8879845577
noncomputable def c3693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3303f8cfe0fcc0f20fc8c3c00c003c03c4c3e
noncomputable def c3693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3693t⟩
theorem c3693t_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693t.values = true := by
  decide +kernel
noncomputable def c3693 : VerifiedNonhalting4 := ⟨c3693M,
  GhostNGram.check_neverHalts c3693M c3693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3693t_closed)⟩
noncomputable def c3694M : Machine 4 := unpackMachine4 8876805597
noncomputable def c3694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033fcf3f0cff33f03ccfe30f8f3e3cf00300cc0c3c03c4ffe
noncomputable def c3694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3694t⟩
theorem c3694t_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694t.values = true := by
  decide +kernel
noncomputable def c3694 : VerifiedNonhalting4 := ⟨c3694M,
  GhostNGram.check_neverHalts c3694M c3694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3694t_closed)⟩
noncomputable def c3695M : Machine 4 := unpackMachine4 10158621217
noncomputable def c3695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f3430d0034c0d3c37ff000c7f3000c3c30f3c00f1
noncomputable def c3695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff3cfff3fc3cffef0ccf3e3cc8c3e33fbf33
noncomputable def c3695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3695tl c3695tr
noncomputable def c3695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3695t⟩
theorem c3695tl_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695tl.values = true := by
  decide +kernel
theorem c3695tr_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695tr.values = true := by
  decide +kernel
theorem c3695t_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3695tl c3695tr (by decide +kernel) c3695tl_closed c3695tr_closed
noncomputable def c3695 : VerifiedNonhalting4 := ⟨c3695M,
  GhostNGram.check_neverHalts c3695M c3695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3695t_closed)⟩
noncomputable def c3696M : Machine 4 := unpackMachine4 10157829217
noncomputable def c3696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc3303f8cfef0cc00200f800d00c00f13034c3e
noncomputable def c3696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3696t⟩
theorem c3696t_closed : every (GhostNGram.checkLocal c3696M c3696S 1) c3696t.values = true := by
  decide +kernel
noncomputable def c3696 : VerifiedNonhalting4 := ⟨c3696M,
  GhostNGram.check_neverHalts c3696M c3696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3696t_closed)⟩
noncomputable def c3697M : Machine 4 := unpackMachine4 10159429217
noncomputable def c3697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0f33f8c3e03f8c3300c800d30340f100c00f00fc403e
noncomputable def c3697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3697t⟩
theorem c3697t_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697t.values = true := by
  decide +kernel
noncomputable def c3697 : VerifiedNonhalting4 := ⟨c3697M,
  GhostNGram.check_neverHalts c3697M c3697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3697t_closed)⟩
noncomputable def c3698M : Machine 4 := unpackMachine4 10158637217
noncomputable def c3698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc323cc8ccd3034f0d3f37ff000c7f3000c3c30f3c00f1
noncomputable def c3698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3c30f003fc0ffc3ff33f3ccffe3cf8cfef0cfff3
noncomputable def c3698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3698tl c3698tr
noncomputable def c3698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3698t⟩
theorem c3698tl_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698tl.values = true := by
  decide +kernel
theorem c3698tr_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698tr.values = true := by
  decide +kernel
theorem c3698t_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3698tl c3698tr (by decide +kernel) c3698tl_closed c3698tr_closed
noncomputable def c3698 : VerifiedNonhalting4 := ⟨c3698M,
  GhostNGram.check_neverHalts c3698M c3698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3698t_closed)⟩
noncomputable def c3699M : Machine 4 := unpackMachine4 10157909217
noncomputable def c3699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f80c230f8f3e00f4c3d00c033003c4f3d
noncomputable def c3699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3fcf33ffbc33fcccc0f
noncomputable def c3699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3699tl c3699tr
noncomputable def c3699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3699t⟩
theorem c3699tl_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tl.values = true := by
  decide +kernel
theorem c3699tr_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tr.values = true := by
  decide +kernel
theorem c3699t_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3699tl c3699tr (by decide +kernel) c3699tl_closed c3699tr_closed
noncomputable def c3699 : VerifiedNonhalting4 := ⟨c3699M,
  GhostNGram.check_neverHalts c3699M c3699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3699t_closed)⟩
noncomputable def c3700M : Machine 4 := unpackMachine4 10159509217
noncomputable def c3700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03f8f3d03c8c3e0fc403d00c03f003c4c3d
noncomputable def c3700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff3cfff33ffbc33fcccc0f
noncomputable def c3700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3700tl c3700tr
noncomputable def c3700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3700t⟩
theorem c3700tl_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700tl.values = true := by
  decide +kernel
theorem c3700tr_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700tr.values = true := by
  decide +kernel
theorem c3700t_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3700tl c3700tr (by decide +kernel) c3700tl_closed c3700tr_closed
noncomputable def c3700 : VerifiedNonhalting4 := ⟨c3700M,
  GhostNGram.check_neverHalts c3700M c3700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3700t_closed)⟩
noncomputable def c3701M : Machine 4 := unpackMachine4 12716965337
noncomputable def c3701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c033f0cc00f0308c3e00c000c03c4cfe
noncomputable def c3701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3701t⟩
theorem c3701t_closed : every (GhostNGram.checkLocal c3701M c3701S 1) c3701t.values = true := by
  decide +kernel
noncomputable def c3701 : VerifiedNonhalting4 := ⟨c3701M,
  GhostNGram.check_neverHalts c3701M c3701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3701t_closed)⟩
noncomputable def c3702M : Machine 4 := unpackMachine4 12716965537
noncomputable def c3702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3333f8033003c3f1030803c00c00f003c4c3e
noncomputable def c3702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3702t⟩
theorem c3702t_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702t.values = true := by
  decide +kernel
noncomputable def c3702 : VerifiedNonhalting4 := ⟨c3702M,
  GhostNGram.check_neverHalts c3702M c3702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3702t_closed)⟩
noncomputable def c3703M : Machine 4 := unpackMachine4 12717173217
noncomputable def c3703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c033f0cc00f0308c3e00c00f10034cfe
noncomputable def c3703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3703t⟩
theorem c3703t_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703t.values = true := by
  decide +kernel
noncomputable def c3703 : VerifiedNonhalting4 := ⟨c3703M,
  GhostNGram.check_neverHalts c3703M c3703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3703t_closed)⟩
noncomputable def c3704M : Machine 4 := unpackMachine4 12717253217
noncomputable def c3704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3333f8033003c03d03080f100c00f00fc4c3e
noncomputable def c3704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3704t⟩
theorem c3704t_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704t.values = true := by
  decide +kernel
noncomputable def c3704 : VerifiedNonhalting4 := ⟨c3704M,
  GhostNGram.check_neverHalts c3704M c3704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3704t_closed)⟩
noncomputable def c3705M : Machine 4 := unpackMachine4 12717765217
noncomputable def c3705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cf8cfe3ff80c200c033003c4c3e
noncomputable def c3705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cf0ffc3cc0ffccfcf3003fc0f
noncomputable def c3705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3705tl c3705tr
noncomputable def c3705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3705t⟩
theorem c3705tl_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tl.values = true := by
  decide +kernel
theorem c3705tr_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tr.values = true := by
  decide +kernel
theorem c3705t_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3705tl c3705tr (by decide +kernel) c3705tl_closed c3705tr_closed
noncomputable def c3705 : VerifiedNonhalting4 := ⟨c3705M,
  GhostNGram.check_neverHalts c3705M c3705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3705t_closed)⟩
noncomputable def c3706M : Machine 4 := unpackMachine4 12717973217
noncomputable def c3706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8c3e3cf8cfe0c340c200c033103c4cc2
noncomputable def c3706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3c00ff0cff33f3ccc0f
noncomputable def c3706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3706tl c3706tr
noncomputable def c3706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3706t⟩
theorem c3706tl_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tl.values = true := by
  decide +kernel
theorem c3706tr_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tr.values = true := by
  decide +kernel
theorem c3706t_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3706tl c3706tr (by decide +kernel) c3706tl_closed c3706tr_closed
noncomputable def c3706 : VerifiedNonhalting4 := ⟨c3706M,
  GhostNGram.check_neverHalts c3706M c3706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3706t_closed)⟩
noncomputable def c3707M : Machine 4 := unpackMachine4 12718053217
noncomputable def c3707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f80c23308c3e03c43f100c00f00cc433d
noncomputable def c3707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f3c3ff0ff3cc00f00cfc33fcccc0f
noncomputable def c3707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3707tl c3707tr
noncomputable def c3707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3707t⟩
theorem c3707tl_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707tl.values = true := by
  decide +kernel
theorem c3707tr_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707tr.values = true := by
  decide +kernel
theorem c3707t_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3707tl c3707tr (by decide +kernel) c3707tl_closed c3707tr_closed
noncomputable def c3707 : VerifiedNonhalting4 := ⟨c3707M,
  GhostNGram.check_neverHalts c3707M c3707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3707t_closed)⟩
noncomputable def c3708M : Machine 4 := unpackMachine4 12718565337
noncomputable def c3708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cfc33003c0f230f8c0c00c000c03c4cfe
noncomputable def c3708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3708t⟩
theorem c3708t_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708t.values = true := by
  decide +kernel
noncomputable def c3708 : VerifiedNonhalting4 := ⟨c3708M,
  GhostNGram.check_neverHalts c3708M c3708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3708t_closed)⟩
noncomputable def c3709M : Machine 4 := unpackMachine4 12718565537
noncomputable def c3709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe03c8c3e3cf80fc03c4c3c00c03f03cf03f1
noncomputable def c3709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c3709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3709tl c3709tr
noncomputable def c3709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3709t⟩
theorem c3709tl_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tl.values = true := by
  decide +kernel
theorem c3709tr_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tr.values = true := by
  decide +kernel
theorem c3709t_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3709tl c3709tr (by decide +kernel) c3709tl_closed c3709tr_closed
noncomputable def c3709 : VerifiedNonhalting4 := ⟨c3709M,
  GhostNGram.check_neverHalts c3709M c3709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3709t_closed)⟩
noncomputable def c3710M : Machine 4 := unpackMachine4 12719365217
noncomputable def c3710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf3e33f8ffe0fc40f200c03f003c4c3e
noncomputable def c3710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0ffccfcf3ffcfc0f
noncomputable def c3710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3710tl c3710tr
noncomputable def c3710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3710t⟩
theorem c3710tl_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tl.values = true := by
  decide +kernel
theorem c3710tr_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tr.values = true := by
  decide +kernel
theorem c3710t_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3710tl c3710tr (by decide +kernel) c3710tl_closed c3710tr_closed
noncomputable def c3710 : VerifiedNonhalting4 := ⟨c3710M,
  GhostNGram.check_neverHalts c3710M c3710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3710t_closed)⟩
noncomputable def c3711M : Machine 4 := unpackMachine4 12719525217
noncomputable def c3711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c033f0cc00f03c8c3e00c00f10fc4cfe
noncomputable def c3711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3711t⟩
theorem c3711t_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711t.values = true := by
  decide +kernel
noncomputable def c3711 : VerifiedNonhalting4 := ⟨c3711M,
  GhostNGram.check_neverHalts c3711M c3711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3711t_closed)⟩
noncomputable def c3712M : Machine 4 := unpackMachine4 15276813397
noncomputable def c3712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30cccfef3fbc3330f8ccdf33700c00c3c3003c40fe
noncomputable def c3712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3712t⟩
theorem c3712t_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712t.values = true := by
  decide +kernel
noncomputable def c3712 : VerifiedNonhalting4 := ⟨c3712M,
  GhostNGram.check_neverHalts c3712M c3712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3712t_closed)⟩
noncomputable def c3713M : Machine 4 := unpackMachine4 15276813597
noncomputable def c3713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3337ccd30fbc3c00c3c30c0f00f1
noncomputable def c3713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3cfc3f33ffc330ff8ffefff8cf3
noncomputable def c3713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3713tl c3713tr
noncomputable def c3713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3713t⟩
theorem c3713tl_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713tl.values = true := by
  decide +kernel
theorem c3713tr_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713tr.values = true := by
  decide +kernel
theorem c3713t_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3713tl c3713tr (by decide +kernel) c3713tl_closed c3713tr_closed
noncomputable def c3713 : VerifiedNonhalting4 := ⟨c3713M,
  GhostNGram.check_neverHalts c3713M c3713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3713t_closed)⟩
noncomputable def c3714M : Machine 4 := unpackMachine4 15276853257
noncomputable def c3714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc3330f8ccdf334cfe03c4f0cfc3030c00c3c30cc330f1
noncomputable def c3714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3714t⟩
theorem c3714t_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714t.values = true := by
  decide +kernel
noncomputable def c3714 : VerifiedNonhalting4 := ⟨c3714M,
  GhostNGram.check_neverHalts c3714M c3714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3714t_closed)⟩
noncomputable def c3715M : Machine 4 := unpackMachine4 15276853357
noncomputable def c3715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3034f0cd0fc33fff00cc3000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c3715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfcff3f3c0fcf3333fcccfc3f3c0cc30fe0f3f8303e3cf34ffcd0f0f8fc33
noncomputable def c3715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c3715tl c3715tr
noncomputable def c3715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3715t⟩
theorem c3715tl_closed : every (GhostNGram.checkLocal c3715M c3715S 2) c3715tl.values = true := by
  decide +kernel
theorem c3715tr_closed : every (GhostNGram.checkLocal c3715M c3715S 2) c3715tr.values = true := by
  decide +kernel
theorem c3715t_closed : every (GhostNGram.checkLocal c3715M c3715S 2) c3715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c3715tl c3715tr (by decide +kernel) c3715tl_closed c3715tr_closed
noncomputable def c3715 : VerifiedNonhalting4 := ⟨c3715M,
  GhostNGram.check_neverHalts c3715M c3715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3715t_closed)⟩
noncomputable def c3716M : Machine 4 := unpackMachine4 15276853397
noncomputable def c3716tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3340ccdfcc3000f1033c7f330fc0300330000c3f0300ccc0330c
noncomputable def c3716tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fcfcff3c0fc0c3f3f0fcf0333c3cc30fe0c0f8333e0cff8fcf3
noncomputable def c3716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c3716tl c3716tr
noncomputable def c3716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c3716t⟩
theorem c3716tl_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716tl.values = true := by
  decide +kernel
theorem c3716tr_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716tr.values = true := by
  decide +kernel
theorem c3716t_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c3716tl c3716tr (by decide +kernel) c3716tl_closed c3716tr_closed
noncomputable def c3716 : VerifiedNonhalting4 := ⟨c3716M,
  GhostNGram.check_neverHalts c3716M c3716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3716t_closed)⟩
noncomputable def c3717M : Machine 4 := unpackMachine4 15276853457
noncomputable def c3717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfef0cfc3ef334c3e33fbcf103c4cf13cf0030f0c033cfcf0ccd
noncomputable def c3717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3717t⟩
theorem c3717t_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717t.values = true := by
  decide +kernel
noncomputable def c3717 : VerifiedNonhalting4 := ⟨c3717M,
  GhostNGram.check_neverHalts c3717M c3717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3717t_closed)⟩
noncomputable def c3718M : Machine 4 := unpackMachine4 15276853597
noncomputable def c3718t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc30fe3c0ccf03f003c4f0cd000c3f0300ccf0303e
noncomputable def c3718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c3718t⟩
theorem c3718t_closed : every (GhostNGram.checkLocal c3718M c3718S 2) c3718t.values = true := by
  decide +kernel
noncomputable def c3718 : VerifiedNonhalting4 := ⟨c3718M,
  GhostNGram.check_neverHalts c3718M c3718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3718t_closed)⟩
noncomputable def c3719M : Machine 4 := unpackMachine4 15277181217
noncomputable def c3719tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb28800aac9016401f236400072ce281946400014340000f96715914c0000a06359000028100000000600b9d8000180314c0000a040000003281
noncomputable def c3719tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x172000369c0028f9693a2ca2000e5c80568000483000a0001a3a51a800092a0172000f9b4a628000302ac8a0000c080028009cb6
noncomputable def c3719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671599461) c3719tl c3719tr
noncomputable def c3719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf83e580018000), (unpackWindows 11 3 5 0x2e651ac6b20164594645318a6ac8a53140028000), c3719t⟩
theorem c3719tl_closed : every (GhostNGram.checkLocal c3719M c3719S 2) c3719tl.values = true := by
  decide +kernel
theorem c3719tr_closed : every (GhostNGram.checkLocal c3719M c3719S 2) c3719tr.values = true := by
  decide +kernel
theorem c3719t_closed : every (GhostNGram.checkLocal c3719M c3719S 2) c3719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671599461) c3719tl c3719tr (by decide +kernel) c3719tl_closed c3719tr_closed
noncomputable def c3719 : VerifiedNonhalting4 := ⟨c3719M,
  GhostNGram.check_neverHalts c3719M c3719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3719t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
