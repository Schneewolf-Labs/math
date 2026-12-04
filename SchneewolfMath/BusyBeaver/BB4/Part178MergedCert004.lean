import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3720M : Machine 4 := unpackMachine4 15277341217
noncomputable def c3720tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b183b41ec40000ed051501583b41ec4000000328100000000600b3a800018064ea00006000005a0a281
noncomputable def c3720tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6326000ed55ec6007684d0166000ed54ac6007684d7b183b41ec58f60ed07b1000a01da1358c6007684d
noncomputable def c3720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702433195953) c3720tll c3720tlr
noncomputable def c3720trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15801d9909ec600079a6000a3b418a8ac600079a663180001239ec6000048e000a001e6998c600079a6
noncomputable def c3720trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x63260002a7d8c4800038301660002a7d8f6000365a631e01d9909ec780766422b18000d9680548000383
noncomputable def c3720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740748125762) c3720trl c3720trr
noncomputable def c3720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3720tl c3720tr
noncomputable def c3720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b400018000), (unpackWindows 12 3 5 0x632602cdec7b18f2b1ec7b1ec6318c2b1802b00028000), c3720t⟩
theorem c3720tll_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tll.values = true := by
  decide +kernel
theorem c3720tlr_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tlr.values = true := by
  decide +kernel
theorem c3720tl_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702433195953) c3720tll c3720tlr (by decide +kernel) c3720tll_closed c3720tlr_closed
theorem c3720trl_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720trl.values = true := by
  decide +kernel
theorem c3720trr_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720trr.values = true := by
  decide +kernel
theorem c3720tr_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740748125762) c3720trl c3720trr (by decide +kernel) c3720trl_closed c3720trr_closed
theorem c3720t_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3720tl c3720tr (by decide +kernel) c3720tl_closed c3720tr_closed
noncomputable def c3720 : VerifiedNonhalting4 := ⟨c3720M,
  GhostNGram.check_neverHalts c3720M c3720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3720t_closed)⟩
noncomputable def c3721M : Machine 4 := unpackMachine4 15278141217
noncomputable def c3721tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0ff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c3721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33433cd3c3343f0d0c3343ccd0cc340c0d00c340c31fffc00031003c40f0d
noncomputable def c3721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3721tll c3721tlr
noncomputable def c3721trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3033033f83cfe003f80c3e0f0f830fe000f833020fc0830020ff34ffcd0f008303e
noncomputable def c3721trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfc3c3f3f0fcf33f0c0fc3f333fccc33330f0ccfc333ccccf03f
noncomputable def c3721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c3721trl c3721trr
noncomputable def c3721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c3721tl c3721tr
noncomputable def c3721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3721t⟩
theorem c3721tll_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tll.values = true := by
  decide +kernel
theorem c3721tlr_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tlr.values = true := by
  decide +kernel
theorem c3721tl_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3721tll c3721tlr (by decide +kernel) c3721tll_closed c3721tlr_closed
theorem c3721trl_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721trl.values = true := by
  decide +kernel
theorem c3721trr_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721trr.values = true := by
  decide +kernel
theorem c3721tr_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c3721trl c3721trr (by decide +kernel) c3721trl_closed c3721trr_closed
theorem c3721t_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c3721tl c3721tr (by decide +kernel) c3721tl_closed c3721tr_closed
noncomputable def c3721 : VerifiedNonhalting4 := ⟨c3721M,
  GhostNGram.check_neverHalts c3721M c3721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3721t_closed)⟩
noncomputable def c3722M : Machine 4 := unpackMachine4 15278621217
noncomputable def c3722tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c3722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d03c3400f103034030dfffc000313cfc3f3f03ffc00c31
noncomputable def c3722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c3722tll c3722tlr
noncomputable def c3722trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc83f323ff3430320f0c833cd3cf343ccd0c334f0cd3f3343fcd
noncomputable def c3722trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfcff333c0fcfc3f3c0ccfc330f0f830fe0f3f8f333
noncomputable def c3722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3722trl c3722trr
noncomputable def c3722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c3722tl c3722tr
noncomputable def c3722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3722t⟩
theorem c3722tll_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tll.values = true := by
  decide +kernel
theorem c3722tlr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tlr.values = true := by
  decide +kernel
theorem c3722tl_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c3722tll c3722tlr (by decide +kernel) c3722tll_closed c3722tlr_closed
theorem c3722trl_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722trl.values = true := by
  decide +kernel
theorem c3722trr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722trr.values = true := by
  decide +kernel
theorem c3722tr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3722trl c3722trr (by decide +kernel) c3722trl_closed c3722trr_closed
theorem c3722t_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c3722tl c3722tr (by decide +kernel) c3722tl_closed c3722tr_closed
noncomputable def c3722 : VerifiedNonhalting4 := ⟨c3722M,
  GhostNGram.check_neverHalts c3722M c3722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3722t_closed)⟩
noncomputable def c3723M : Machine 4 := unpackMachine4 15278781217
noncomputable def c3723tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x51d471500003e59c540003a8e2810001cb38a06719800050d994e0000a06719800028100000000600b9d8000180394e0000a040000003281
noncomputable def c3723tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ce2ea3a934b38aa8ea4d8ce2aa3a934002ba8ea4d2ce2002a936338800aa4d9c660551d14059d1d47459c674751d14002aa8ea4d
noncomputable def c3723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24026367813) c3723tll c3723tlr
noncomputable def c3723trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23328000382000a0001a38002807cb650172000f9b4a7280003820166ea3a346719ba8e8d19c66002a344059aa8e8d19c66aa3a344059807c8d9
noncomputable def c3723trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x172000369c0028f969ba2ce2000e7c80568000483000b47526e8b38d1d49ba000a00272d8b3881549ba8ce205526ea338d1d49ba
noncomputable def c3723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420348291498) c3723trl c3723trr
noncomputable def c3723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420409690701) c3723tl c3723tr
noncomputable def c3723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7c1f2d47500aa3a8e551c00280018000), (unpackWindows 11 3 5 0x2e671980b38ce259c66539ca78cca53940028000), c3723t⟩
theorem c3723tll_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tll.values = true := by
  decide +kernel
theorem c3723tlr_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tlr.values = true := by
  decide +kernel
theorem c3723tl_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24026367813) c3723tll c3723tlr (by decide +kernel) c3723tll_closed c3723tlr_closed
theorem c3723trl_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723trl.values = true := by
  decide +kernel
theorem c3723trr_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723trr.values = true := by
  decide +kernel
theorem c3723tr_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420348291498) c3723trl c3723trr (by decide +kernel) c3723trl_closed c3723trr_closed
theorem c3723t_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420409690701) c3723tl c3723tr (by decide +kernel) c3723tl_closed c3723tr_closed
noncomputable def c3723 : VerifiedNonhalting4 := ⟨c3723M,
  GhostNGram.check_neverHalts c3723M c3723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3723t_closed)⟩
noncomputable def c3724M : Machine 4 := unpackMachine4 15278941217
noncomputable def c3724tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5ae739cd4002c1ce735015ae739cd40000ed0515000ae739cd4ad6b9ce7350000e73945400039ca28100016828a05b3a800018000000000600b3a80001800000000ca0400041ce515
noncomputable def c3724tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad6807684d0166000ed54002807684d2b5a3b41cd5ad68ed07352b5a01da134ad6da0e7356b5b6839cd4002da0e7352b5b0739cd5ad6c1ce735015b6839cd40568ed0735
noncomputable def c3724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23288670005) c3724tll c3724tlr
noncomputable def c3724trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56c1ce6ba2b5b0739ae8ad6b9ce6ba000a3b41aa8056b9ce6ba6b5ae739ae9ad680079a6000ae739aa800280079a6000a0001239ad6800048e2b5a001e698002c1ce6aa
noncomputable def c3724trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x598000a9f6b660002a7c05480003832b5a000db69ad680036da6b520000e0dad68ed06ba015a01d9b09ad6da0e6ba015b6839ae8ad6da0e6ba2b5a3b41ae9ad680766c2
noncomputable def c3724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844354803386) c3724trl c3724trr
noncomputable def c3724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1845091122005) c3724tl c3724tr
noncomputable def c3724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d87685a0e839ce7380018000), (unpackWindows 7 3 5 0xd6cc059b5ad2b5a02b40028000), c3724t⟩
theorem c3724tll_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tll.values = true := by
  decide +kernel
theorem c3724tlr_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tlr.values = true := by
  decide +kernel
theorem c3724tl_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23288670005) c3724tll c3724tlr (by decide +kernel) c3724tll_closed c3724tlr_closed
theorem c3724trl_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724trl.values = true := by
  decide +kernel
theorem c3724trr_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724trr.values = true := by
  decide +kernel
theorem c3724tr_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844354803386) c3724trl c3724trr (by decide +kernel) c3724trl_closed c3724trr_closed
theorem c3724t_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1845091122005) c3724tl c3724tr (by decide +kernel) c3724tl_closed c3724tr_closed
noncomputable def c3724 : VerifiedNonhalting4 := ⟨c3724M,
  GhostNGram.check_neverHalts c3724M c3724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3724t_closed)⟩
noncomputable def c3725M : Machine 4 := unpackMachine4 15279101217
noncomputable def c3725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3343f0d3c3340c0d000c400f10cc37f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c3725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3f0fcf33f3fcccfc333ccccf03f0f3f83c3e0c3f83c323ff3430320c0f8f033
noncomputable def c3725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c3725tl c3725tr
noncomputable def c3725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3725t⟩
theorem c3725tl_closed : every (GhostNGram.checkLocal c3725M c3725S 2) c3725tl.values = true := by
  decide +kernel
theorem c3725tr_closed : every (GhostNGram.checkLocal c3725M c3725S 2) c3725tr.values = true := by
  decide +kernel
theorem c3725t_closed : every (GhostNGram.checkLocal c3725M c3725S 2) c3725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c3725tl c3725tr (by decide +kernel) c3725tl_closed c3725tr_closed
noncomputable def c3725 : VerifiedNonhalting4 := ⟨c3725M,
  GhostNGram.check_neverHalts c3725M c3725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3725t_closed)⟩
noncomputable def c3726M : Machine 4 := unpackMachine4 15279741217
noncomputable def c3726tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c3726tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd3c3340f0d00c34330d0fc340c31003c7fff0fcfc0fff0000c40c0d
noncomputable def c3726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c3726tll c3726tlr
noncomputable def c3726trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe0c3f8303e0ccc83f320f0f8ffcd0c0c8f3cd3f33433cd0ff343c32
noncomputable def c3726trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3fcfc333f0f0fcfc3f3ccfcff330c0fcfc330f3f8f0333ccccf03f
noncomputable def c3726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c3726trl c3726trr
noncomputable def c3726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3726tl c3726tr
noncomputable def c3726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3726t⟩
theorem c3726tll_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tll.values = true := by
  decide +kernel
theorem c3726tlr_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tlr.values = true := by
  decide +kernel
theorem c3726tl_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c3726tll c3726tlr (by decide +kernel) c3726tll_closed c3726tlr_closed
theorem c3726trl_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726trl.values = true := by
  decide +kernel
theorem c3726trr_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726trr.values = true := by
  decide +kernel
theorem c3726tr_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c3726trl c3726trr (by decide +kernel) c3726trl_closed c3726trr_closed
theorem c3726t_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3726tl c3726tr (by decide +kernel) c3726tl_closed c3726tr_closed
noncomputable def c3726 : VerifiedNonhalting4 := ⟨c3726M,
  GhostNGram.check_neverHalts c3726M c3726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3726t_closed)⟩
noncomputable def c3727M : Machine 4 := unpackMachine4 15276869237
noncomputable def c3727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833e3337ccd30f80f133c7c3000c3030f033cf1
noncomputable def c3727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cfcf3f0fcffefffbcfefcf8cfe0ffbc33
noncomputable def c3727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3727tl c3727tr
noncomputable def c3727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3727t⟩
theorem c3727tl_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727tl.values = true := by
  decide +kernel
theorem c3727tr_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727tr.values = true := by
  decide +kernel
theorem c3727t_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3727tl c3727tr (by decide +kernel) c3727tl_closed c3727tr_closed
noncomputable def c3727 : VerifiedNonhalting4 := ⟨c3727M,
  GhostNGram.check_neverHalts c3727M c3727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3727t_closed)⟩
noncomputable def c3728M : Machine 4 := unpackMachine4 15276869337
noncomputable def c3728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf8ccdf334c3e3033c0c00c3c3000300f1
noncomputable def c3728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3cfc3f3ffbffe33fbcfe0ffbc33
noncomputable def c3728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3728tl c3728tr
noncomputable def c3728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3728t⟩
theorem c3728tl_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tl.values = true := by
  decide +kernel
theorem c3728tr_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tr.values = true := by
  decide +kernel
theorem c3728t_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3728tl c3728tr (by decide +kernel) c3728tl_closed c3728tr_closed
noncomputable def c3728 : VerifiedNonhalting4 := ⟨c3728M,
  GhostNGram.check_neverHalts c3728M c3728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3728t_closed)⟩
noncomputable def c3729M : Machine 4 := unpackMachine4 15276869357
noncomputable def c3729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f803e30f833e3334c0df037c0c00c3c3003c7ccd
noncomputable def c3729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f33cfcf3f0ffffe30cc3fe33fbcfe3ffbc33
noncomputable def c3729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3729tl c3729tr
noncomputable def c3729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3729t⟩
theorem c3729tl_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729tl.values = true := by
  decide +kernel
theorem c3729tr_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729tr.values = true := by
  decide +kernel
theorem c3729t_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3729tl c3729tr (by decide +kernel) c3729tl_closed c3729tr_closed
noncomputable def c3729 : VerifiedNonhalting4 := ⟨c3729M,
  GhostNGram.check_neverHalts c3729M c3729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3729t_closed)⟩
noncomputable def c3730M : Machine 4 := unpackMachine4 15276869377
noncomputable def c3730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8c3ef0f833e03c4ccd00c3c30f033ccd
noncomputable def c3730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3730tl c3730tr
noncomputable def c3730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3730t⟩
theorem c3730tl_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730tl.values = true := by
  decide +kernel
theorem c3730tr_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730tr.values = true := by
  decide +kernel
theorem c3730t_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3730tl c3730tr (by decide +kernel) c3730tl_closed c3730tr_closed
noncomputable def c3730 : VerifiedNonhalting4 := ⟨c3730M,
  GhostNGram.check_neverHalts c3730M c3730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3730t_closed)⟩
noncomputable def c3731M : Machine 4 := unpackMachine4 15276869397
noncomputable def c3731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33f8c3e0cf8f3e03c4ccd00c3c30f033ccd
noncomputable def c3731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfff0cccf30ff8ffefffbcf3
noncomputable def c3731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3731tl c3731tr
noncomputable def c3731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3731t⟩
theorem c3731tl_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tl.values = true := by
  decide +kernel
theorem c3731tr_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tr.values = true := by
  decide +kernel
theorem c3731t_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3731tl c3731tr (by decide +kernel) c3731tl_closed c3731tr_closed
noncomputable def c3731 : VerifiedNonhalting4 := ⟨c3731M,
  GhostNGram.check_neverHalts c3731M c3731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3731t_closed)⟩
noncomputable def c3732M : Machine 4 := unpackMachine4 15276869437
noncomputable def c3732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3732tl c3732tr
noncomputable def c3732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3732t⟩
theorem c3732tl_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tl.values = true := by
  decide +kernel
theorem c3732tr_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tr.values = true := by
  decide +kernel
theorem c3732t_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3732tl c3732tr (by decide +kernel) c3732tl_closed c3732tr_closed
noncomputable def c3732 : VerifiedNonhalting4 := ⟨c3732M,
  GhostNGram.check_neverHalts c3732M c3732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3732t_closed)⟩
noncomputable def c3733M : Machine 4 := unpackMachine4 15276869497
noncomputable def c3733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3733tl c3733tr
noncomputable def c3733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3733t⟩
theorem c3733tl_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tl.values = true := by
  decide +kernel
theorem c3733tr_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tr.values = true := by
  decide +kernel
theorem c3733t_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3733tl c3733tr (by decide +kernel) c3733tl_closed c3733tr_closed
noncomputable def c3733 : VerifiedNonhalting4 := ⟨c3733M,
  GhostNGram.check_neverHalts c3733M c3733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3733t_closed)⟩
noncomputable def c3734M : Machine 4 := unpackMachine4 15276869537
noncomputable def c3734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3e0cf8ccd03c43f1f334ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c3734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fcff3ffcccff33cfffef0cc3fe33fbcfe3ffbcf3
noncomputable def c3734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3734tl c3734tr
noncomputable def c3734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3734t⟩
theorem c3734tl_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tl.values = true := by
  decide +kernel
theorem c3734tr_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tr.values = true := by
  decide +kernel
theorem c3734t_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3734tl c3734tr (by decide +kernel) c3734tl_closed c3734tr_closed
noncomputable def c3734 : VerifiedNonhalting4 := ⟨c3734M,
  GhostNGram.check_neverHalts c3734M c3734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3734t_closed)⟩
noncomputable def c3735M : Machine 4 := unpackMachine4 15276869557
noncomputable def c3735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3735tl c3735tr
noncomputable def c3735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3735t⟩
theorem c3735tl_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tl.values = true := by
  decide +kernel
theorem c3735tr_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tr.values = true := by
  decide +kernel
theorem c3735t_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3735tl c3735tr (by decide +kernel) c3735tl_closed c3735tr_closed
noncomputable def c3735 : VerifiedNonhalting4 := ⟨c3735M,
  GhostNGram.check_neverHalts c3735M c3735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3735t_closed)⟩
noncomputable def c3736M : Machine 4 := unpackMachine4 15276869577
noncomputable def c3736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3736tl c3736tr
noncomputable def c3736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3736t⟩
theorem c3736tl_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tl.values = true := by
  decide +kernel
theorem c3736tr_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tr.values = true := by
  decide +kernel
theorem c3736t_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3736tl c3736tr (by decide +kernel) c3736tl_closed c3736tr_closed
noncomputable def c3736 : VerifiedNonhalting4 := ⟨c3736M,
  GhostNGram.check_neverHalts c3736M c3736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3736t_closed)⟩
noncomputable def c3737M : Machine 4 := unpackMachine4 15276869597
noncomputable def c3737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3737tl c3737tr
noncomputable def c3737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3737t⟩
theorem c3737tl_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tl.values = true := by
  decide +kernel
theorem c3737tr_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tr.values = true := by
  decide +kernel
theorem c3737t_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3737tl c3737tr (by decide +kernel) c3737tl_closed c3737tr_closed
noncomputable def c3737 : VerifiedNonhalting4 := ⟨c3737M,
  GhostNGram.check_neverHalts c3737M c3737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3737t_closed)⟩
noncomputable def c3738M : Machine 4 := unpackMachine4 15277197217
noncomputable def c3738tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc033f03cfc3f3f0ffcc0f0f0000c3f030ff0c0fcf0
noncomputable def c3738tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd3c334fccd0cf340c0dfffc000f1000340f0d
noncomputable def c3738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3738tll c3738tlr
noncomputable def c3738trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0330c3f83cfe000cc303e3ff3400c2033083c3e
noncomputable def c3738trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f0ccfc0f3f0fcfcf03f3f0cc0f333fcccfc3f
noncomputable def c3738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c3738trl c3738trr
noncomputable def c3738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3738tl c3738tr
noncomputable def c3738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3738t⟩
theorem c3738tll_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738tll.values = true := by
  decide +kernel
theorem c3738tlr_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738tlr.values = true := by
  decide +kernel
theorem c3738tl_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3738tll c3738tlr (by decide +kernel) c3738tll_closed c3738tlr_closed
theorem c3738trl_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738trl.values = true := by
  decide +kernel
theorem c3738trr_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738trr.values = true := by
  decide +kernel
theorem c3738tr_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c3738trl c3738trr (by decide +kernel) c3738trl_closed c3738trr_closed
theorem c3738t_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3738tl c3738tr (by decide +kernel) c3738tl_closed c3738tr_closed
noncomputable def c3738 : VerifiedNonhalting4 := ⟨c3738M,
  GhostNGram.check_neverHalts c3738M c3738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3738t_closed)⟩
noncomputable def c3739M : Machine 4 := unpackMachine4 15277517217
noncomputable def c3739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400f13c33433f0000c3f0303c3c03ff0
noncomputable def c3739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcf03f0ccfcf03303308303e0c3f80f33
noncomputable def c3739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3739tl c3739tr
noncomputable def c3739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3739t⟩
theorem c3739tl_closed : every (GhostNGram.checkLocal c3739M c3739S 2) c3739tl.values = true := by
  decide +kernel
theorem c3739tr_closed : every (GhostNGram.checkLocal c3739M c3739S 2) c3739tr.values = true := by
  decide +kernel
theorem c3739t_closed : every (GhostNGram.checkLocal c3739M c3739S 2) c3739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3739tl c3739tr (by decide +kernel) c3739tl_closed c3739tr_closed
noncomputable def c3739 : VerifiedNonhalting4 := ⟨c3739M,
  GhostNGram.check_neverHalts c3739M c3739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3739t_closed)⟩
noncomputable def c3740M : Machine 4 := unpackMachine4 15277997217
noncomputable def c3740tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc3f0f03f3c3fcf0fccc3ff30000c3f030ff0c0f0f0
noncomputable def c3740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cd03f34f0cd3f33433cd00cc400f10ffc0fff0fffc0030d
noncomputable def c3740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c3740tll c3740tlr
noncomputable def c3740trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033030cc3c3e0c3f83cfe033083cc23ff3400c20c308303e
noncomputable def c3740trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfcf33f03cfc3f3f3c0fcfc3f3cccc0f333fccc333f
noncomputable def c3740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c3740trl c3740trr
noncomputable def c3740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3740tl c3740tr
noncomputable def c3740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3740t⟩
theorem c3740tll_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740tll.values = true := by
  decide +kernel
theorem c3740tlr_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740tlr.values = true := by
  decide +kernel
theorem c3740tl_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c3740tll c3740tlr (by decide +kernel) c3740tll_closed c3740tlr_closed
theorem c3740trl_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740trl.values = true := by
  decide +kernel
theorem c3740trr_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740trr.values = true := by
  decide +kernel
theorem c3740tr_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c3740trl c3740trr (by decide +kernel) c3740trl_closed c3740trr_closed
theorem c3740t_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3740tl c3740tr (by decide +kernel) c3740tl_closed c3740tr_closed
noncomputable def c3740 : VerifiedNonhalting4 := ⟨c3740M,
  GhostNGram.check_neverHalts c3740M c3740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3740t_closed)⟩
noncomputable def c3741M : Machine 4 := unpackMachine4 15278157217
noncomputable def c3741tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc3f0f03f3c3fcf0fccc3ff30000c3f030ff0c0f0f0
noncomputable def c3741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f34fccd0cf34f3cdfffc000f1fcfc03ff03ffc0f0cd
noncomputable def c3741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c3741tll c3741tlr
noncomputable def c3741trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc3c3e0c3f83cfe00c080cc23ff34000203008303e
noncomputable def c3741trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfcf33f03cfc3f3f3c0fcfc3f3cccc0f333fccc333f
noncomputable def c3741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c3741trl c3741trr
noncomputable def c3741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3741tl c3741tr
noncomputable def c3741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3741t⟩
theorem c3741tll_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tll.values = true := by
  decide +kernel
theorem c3741tlr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tlr.values = true := by
  decide +kernel
theorem c3741tl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c3741tll c3741tlr (by decide +kernel) c3741tll_closed c3741tlr_closed
theorem c3741trl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trl.values = true := by
  decide +kernel
theorem c3741trr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trr.values = true := by
  decide +kernel
theorem c3741tr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c3741trl c3741trr (by decide +kernel) c3741trl_closed c3741trr_closed
theorem c3741t_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3741tl c3741tr (by decide +kernel) c3741tl_closed c3741tr_closed
noncomputable def c3741 : VerifiedNonhalting4 := ⟨c3741M,
  GhostNGram.check_neverHalts c3741M c3741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3741t_closed)⟩
noncomputable def c3742M : Machine 4 := unpackMachine4 15278317217
noncomputable def c3742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0ffc000f13c334fcf0000c3f0303c3c033f0
noncomputable def c3742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03cccf03f0ccfcf03303308303e0c3f80333
noncomputable def c3742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3742tl c3742tr
noncomputable def c3742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3742t⟩
theorem c3742tl_closed : every (GhostNGram.checkLocal c3742M c3742S 2) c3742tl.values = true := by
  decide +kernel
theorem c3742tr_closed : every (GhostNGram.checkLocal c3742M c3742S 2) c3742tr.values = true := by
  decide +kernel
theorem c3742t_closed : every (GhostNGram.checkLocal c3742M c3742S 2) c3742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3742tl c3742tr (by decide +kernel) c3742tl_closed c3742tr_closed
noncomputable def c3742 : VerifiedNonhalting4 := ⟨c3742M,
  GhostNGram.check_neverHalts c3742M c3742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3742t_closed)⟩
noncomputable def c3743M : Machine 4 := unpackMachine4 15278797217
noncomputable def c3743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc34f0cd0ffc000f10cc34f0f03f3c03330000c3f0300fcc033f0
noncomputable def c3743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc0f3f03cccf03f030fc30fe3c0cc0cf20cf340fcd0c0f80333
noncomputable def c3743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c3743tl c3743tr
noncomputable def c3743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3743t⟩
theorem c3743tl_closed : every (GhostNGram.checkLocal c3743M c3743S 2) c3743tl.values = true := by
  decide +kernel
theorem c3743tr_closed : every (GhostNGram.checkLocal c3743M c3743S 2) c3743tr.values = true := by
  decide +kernel
theorem c3743t_closed : every (GhostNGram.checkLocal c3743M c3743S 2) c3743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c3743tl c3743tr (by decide +kernel) c3743tl_closed c3743tr_closed
noncomputable def c3743 : VerifiedNonhalting4 := ⟨c3743M,
  GhostNGram.check_neverHalts c3743M c3743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3743t_closed)⟩
noncomputable def c3744M : Machine 4 := unpackMachine4 15279117217
noncomputable def c3744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf34fff0003c4f0cd0cfc0f3f0000c3f0303c3c03ff0
noncomputable def c3744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcf03f0ccfc0f3f0c3f8f0330ff340cf20c0f80f33
noncomputable def c3744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3744tl c3744tr
noncomputable def c3744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3744t⟩
theorem c3744tl_closed : every (GhostNGram.checkLocal c3744M c3744S 2) c3744tl.values = true := by
  decide +kernel
theorem c3744tr_closed : every (GhostNGram.checkLocal c3744M c3744S 2) c3744tr.values = true := by
  decide +kernel
theorem c3744t_closed : every (GhostNGram.checkLocal c3744M c3744S 2) c3744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3744tl c3744tr (by decide +kernel) c3744tl_closed c3744tr_closed
noncomputable def c3744 : VerifiedNonhalting4 := ⟨c3744M,
  GhostNGram.check_neverHalts c3744M c3744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3744t_closed)⟩
noncomputable def c3745M : Machine 4 := unpackMachine4 15279597217
noncomputable def c3745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33433cd003c4fff0fffc003f1fcfc033f03cfc0f0f0000c3f0303f3c03ff0
noncomputable def c3745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3fcfc333f03cccf03f03cfc30fe0f3f80cf20ff34ffcd0c0f8f033
noncomputable def c3745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3745tl c3745tr
noncomputable def c3745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3745t⟩
theorem c3745tl_closed : every (GhostNGram.checkLocal c3745M c3745S 2) c3745tl.values = true := by
  decide +kernel
theorem c3745tr_closed : every (GhostNGram.checkLocal c3745M c3745S 2) c3745tr.values = true := by
  decide +kernel
theorem c3745t_closed : every (GhostNGram.checkLocal c3745M c3745S 2) c3745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3745tl c3745tr (by decide +kernel) c3745tl_closed c3745tr_closed
noncomputable def c3745 : VerifiedNonhalting4 := ⟨c3745M,
  GhostNGram.check_neverHalts c3745M c3745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3745t_closed)⟩
noncomputable def c3746M : Machine 4 := unpackMachine4 15279757217
noncomputable def c3746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400f13c33433cd3f3c033f0000c3f0303c3c03ff0
noncomputable def c3746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03cccf03f0ccfc30fe00fc80ff20c0f8f033
noncomputable def c3746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c3746tl c3746tr
noncomputable def c3746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3746t⟩
theorem c3746tl_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tl.values = true := by
  decide +kernel
theorem c3746tr_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tr.values = true := by
  decide +kernel
theorem c3746t_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c3746tl c3746tr (by decide +kernel) c3746tl_closed c3746tr_closed
noncomputable def c3746 : VerifiedNonhalting4 := ⟨c3746M,
  GhostNGram.check_neverHalts c3746M c3746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3746t_closed)⟩
noncomputable def c3747M : Machine 4 := unpackMachine4 15279917217
noncomputable def c3747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400f13c33433cd3f3c033f0000c3f0303c3c03ff0
noncomputable def c3747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0ff33c0fc333f3c0cc0f3303fc8303e0c3f803f3
noncomputable def c3747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c3747tl c3747tr
noncomputable def c3747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3747t⟩
theorem c3747tl_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747tl.values = true := by
  decide +kernel
theorem c3747tr_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747tr.values = true := by
  decide +kernel
theorem c3747t_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c3747tl c3747tr (by decide +kernel) c3747tl_closed c3747tr_closed
noncomputable def c3747 : VerifiedNonhalting4 := ⟨c3747M,
  GhostNGram.check_neverHalts c3747M c3747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3747t_closed)⟩
noncomputable def c3748M : Machine 4 := unpackMachine4 15276933257
noncomputable def c3748tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x362d7950000d78ca040000e2d795000a01ee97000280716d0000b16c5b4000000032812ae601c50d0ab9c5b16a0000b16ee8b000045af18000000000600b7c80001802ae601c5a80ab9c5b1434
noncomputable def c3748tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55b62d9bf016e000327c0558e2d9bf000a001eeb8002800058e000b16bd6380558000383016838b63b405b8003de50168000e3b40558e2ddcd5cd038b6315734362d8c50156d8b773405a362d8ed
noncomputable def c3748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594506623173) c3748tl c3748tr
noncomputable def c3748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x116c4038c5af6c5a38b40018000), (unpackWindows 5 3 5 0xb72ae602ac0028000), c3748t⟩
theorem c3748tl_closed : every (GhostNGram.checkLocal c3748M c3748S 2) c3748tl.values = true := by
  decide +kernel
theorem c3748tr_closed : every (GhostNGram.checkLocal c3748M c3748S 2) c3748tr.values = true := by
  decide +kernel
theorem c3748t_closed : every (GhostNGram.checkLocal c3748M c3748S 2) c3748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594506623173) c3748tl c3748tr (by decide +kernel) c3748tl_closed c3748tr_closed
noncomputable def c3748 : VerifiedNonhalting4 := ⟨c3748M,
  GhostNGram.check_neverHalts c3748M c3748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3748t_closed)⟩
noncomputable def c3749M : Machine 4 := unpackMachine4 15276933277
noncomputable def c3749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdff300f1c3c73cc00c3c300f30fcc
noncomputable def c3749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccfe30f80fec3fbcfe
noncomputable def c3749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3749tl c3749tr
noncomputable def c3749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3749t⟩
theorem c3749tl_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tl.values = true := by
  decide +kernel
theorem c3749tr_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tr.values = true := by
  decide +kernel
theorem c3749t_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3749tl c3749tr (by decide +kernel) c3749tl_closed c3749tr_closed
noncomputable def c3749 : VerifiedNonhalting4 := ⟨c3749M,
  GhostNGram.check_neverHalts c3749M c3749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3749t_closed)⟩
noncomputable def c3750M : Machine 4 := unpackMachine4 15276933357
noncomputable def c3750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10cf303fcc003c7f3f0000c3f030033c3fff0
noncomputable def c3750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcf0333c0fc30fe3c3f4fffd0c0f83cfe
noncomputable def c3750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c3750tl c3750tr
noncomputable def c3750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3750t⟩
theorem c3750tl_closed : every (GhostNGram.checkLocal c3750M c3750S 2) c3750tl.values = true := by
  decide +kernel
theorem c3750tr_closed : every (GhostNGram.checkLocal c3750M c3750S 2) c3750tr.values = true := by
  decide +kernel
theorem c3750t_closed : every (GhostNGram.checkLocal c3750M c3750S 2) c3750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c3750tl c3750tr (by decide +kernel) c3750tl_closed c3750tr_closed
noncomputable def c3750 : VerifiedNonhalting4 := ⟨c3750M,
  GhostNGram.check_neverHalts c3750M c3750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3750t_closed)⟩
noncomputable def c3751M : Machine 4 := unpackMachine4 15276933377
noncomputable def c3751tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f4f3ccfcf3000f13c333f0cc000c3f030fc03033cc
noncomputable def c3751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f83f3e3fcfbff3e3ccfbf33e3c0fbf03e0ccf80f3e
noncomputable def c3751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3751tll c3751tlr
noncomputable def c3751trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0333c3ccfffeffff8f033fcff80ffefc3f833fe3cff83ffe
noncomputable def c3751trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3ff3c0fff03f0cfccf3f3fcfccf0ff
noncomputable def c3751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c3751trl c3751trr
noncomputable def c3751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c3751tl c3751tr
noncomputable def c3751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3751t⟩
theorem c3751tll_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751tll.values = true := by
  decide +kernel
theorem c3751tlr_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751tlr.values = true := by
  decide +kernel
theorem c3751tl_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3751tll c3751tlr (by decide +kernel) c3751tll_closed c3751tlr_closed
theorem c3751trl_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751trl.values = true := by
  decide +kernel
theorem c3751trr_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751trr.values = true := by
  decide +kernel
theorem c3751tr_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c3751trl c3751trr (by decide +kernel) c3751trl_closed c3751trr_closed
theorem c3751t_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c3751tl c3751tr (by decide +kernel) c3751tl_closed c3751tr_closed
noncomputable def c3751 : VerifiedNonhalting4 := ⟨c3751M,
  GhostNGram.check_neverHalts c3751M c3751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3751t_closed)⟩
noncomputable def c3752M : Machine 4 := unpackMachine4 15276933397
noncomputable def c3752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc7ffcc003c7f3ccfc33033cc0ff33fff003fc03ff00cfc00030fc0c3f0f0fcfc3f00c
noncomputable def c3752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff03cfcf03f3ccfcff3f0fff830fe0cff8fffd3cff40ffd0c0f8f033
noncomputable def c3752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3752tl c3752tr
noncomputable def c3752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3752t⟩
theorem c3752tl_closed : every (GhostNGram.checkLocal c3752M c3752S 2) c3752tl.values = true := by
  decide +kernel
theorem c3752tr_closed : every (GhostNGram.checkLocal c3752M c3752S 2) c3752tr.values = true := by
  decide +kernel
theorem c3752t_closed : every (GhostNGram.checkLocal c3752M c3752S 2) c3752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3752tl c3752tr (by decide +kernel) c3752tl_closed c3752tr_closed
noncomputable def c3752 : VerifiedNonhalting4 := ⟨c3752M,
  GhostNGram.check_neverHalts c3752M c3752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3752t_closed)⟩
noncomputable def c3753M : Machine 4 := unpackMachine4 15276933457
noncomputable def c3753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef3f4c3ef3fbffc03c43fc00c3c303ff0cfd
noncomputable def c3753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3753t⟩
theorem c3753t_closed : every (GhostNGram.checkLocal c3753M c3753S 1) c3753t.values = true := by
  decide +kernel
noncomputable def c3753 : VerifiedNonhalting4 := ⟨c3753M,
  GhostNGram.check_neverHalts c3753M c3753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3753t_closed)⟩
noncomputable def c3754M : Machine 4 := unpackMachine4 15276933477
noncomputable def c3754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef3f4c3ef3fbffc03c43fc00c3c303ff0cfd
noncomputable def c3754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3754t⟩
theorem c3754t_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754t.values = true := by
  decide +kernel
noncomputable def c3754 : VerifiedNonhalting4 := ⟨c3754M,
  GhostNGram.check_neverHalts c3754M c3754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3754t_closed)⟩
noncomputable def c3755M : Machine 4 := unpackMachine4 15276933577
noncomputable def c3755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fe0c3f8f0fefc3f400f13c3f4303e3cff3f0fc0cff3f03c000c3f0303c3f3f3fc
noncomputable def c3755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3fffc3fff03f3c3fc33ff3c0ccfffeffff80ffe3cffbf3fe0fff8f03f
noncomputable def c3755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3755tl c3755tr
noncomputable def c3755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3755t⟩
theorem c3755tl_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tl.values = true := by
  decide +kernel
theorem c3755tr_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tr.values = true := by
  decide +kernel
theorem c3755t_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3755tl c3755tr (by decide +kernel) c3755tl_closed c3755tr_closed
noncomputable def c3755 : VerifiedNonhalting4 := ⟨c3755M,
  GhostNGram.check_neverHalts c3755M c3755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3755t_closed)⟩
noncomputable def c3756M : Machine 4 := unpackMachine4 15276933597
noncomputable def c3756t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc30fe3c0ccf03f003c4f0fd000c3f0300cff0303e
noncomputable def c3756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3756t⟩
theorem c3756t_closed : every (GhostNGram.checkLocal c3756M c3756S 2) c3756t.values = true := by
  decide +kernel
noncomputable def c3756 : VerifiedNonhalting4 := ⟨c3756M,
  GhostNGram.check_neverHalts c3756M c3756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3756t_closed)⟩
noncomputable def c3757M : Machine 4 := unpackMachine4 15276941257
noncomputable def c3757tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b78000048d00003fe5e55b5bff2f87c0000000ca040007f2f2812d6e000e1f1b5b800387c00000000600bbe80001806efa0000600b5bff2f87c
noncomputable def c3757tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b5bff336c1000b97ff354b5b80096c16d6e0025b04b5bff336c16d6effe5ed6b780ff99bd2d6e3fe5ed5b5b8ff97b52d6effe5ed6b783ff99bd
noncomputable def c3757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67082133) c3757tll c3757tlr
noncomputable def c3757trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28ff9abe000affe6af8002800058eadda0002a980028007daeadda01ff3b405d8003ff5016bfcbff76edaff2ffdd000a01ff3b6edd8003ff5
noncomputable def c3757trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb6b97fef9c05a807fbe7bb6a01fef9c05ae5ffbe7bb6a0000e0c05d8000e9faddaffe6b3ab768007dd601560000e0eedd8000e9f
noncomputable def c3757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986763852494) c3757trl c3757trr
noncomputable def c3757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986854055125) c3757tl c3757tr
noncomputable def c3757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197fc03fbff91ff3fcbc0018000), (unpackWindows 9 3 5 0x5dbb0176dadcb5bddb5016b5bb40028000), c3757t⟩
theorem c3757tll_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tll.values = true := by
  decide +kernel
theorem c3757tlr_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tlr.values = true := by
  decide +kernel
theorem c3757tl_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67082133) c3757tll c3757tlr (by decide +kernel) c3757tll_closed c3757tlr_closed
theorem c3757trl_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757trl.values = true := by
  decide +kernel
theorem c3757trr_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757trr.values = true := by
  decide +kernel
theorem c3757tr_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986763852494) c3757trl c3757trr (by decide +kernel) c3757trl_closed c3757trr_closed
theorem c3757t_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986854055125) c3757tl c3757tr (by decide +kernel) c3757tl_closed c3757tr_closed
noncomputable def c3757 : VerifiedNonhalting4 := ⟨c3757M,
  GhostNGram.check_neverHalts c3757M c3757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3757t_closed)⟩
noncomputable def c3758M : Machine 4 := unpackMachine4 15276941457
noncomputable def c3758tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fcbca04b5bce6d8fc0000000ca04b5b812d8fc00000000600bbe80001802d6e000e3f0b5ba66d8fc
noncomputable def c3758tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6e04cdb16b78ce739b52d6e0025b16b7881339b500003fe5e5400037f9795ade200266d6b78a6739b5
noncomputable def c3758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987283973261) c3758tll c3758tlr
noncomputable def c3758trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x176000ffd405ace6dfdd000a01ff3b405a812dfdd2d6f39cdb14002a5bfcd5000b36ff35405aa66dfdd
noncomputable def c3758trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16b36fef9c05a807fbe7016a96fef9c0558000383000a001f6b80028ff9abe000adfe6af805d8000e9f
noncomputable def c3758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c3758trl c3758trr
noncomputable def c3758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780516406981) c3758tl c3758tr
noncomputable def c3758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26dfa5bf00fedfe47fcce734ce604ce736a66d025a00240018000), (unpackWindows 5 3 5 0xbb2d6e02d40028000), c3758t⟩
theorem c3758tll_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758tll.values = true := by
  decide +kernel
theorem c3758tlr_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758tlr.values = true := by
  decide +kernel
theorem c3758tl_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987283973261) c3758tll c3758tlr (by decide +kernel) c3758tll_closed c3758tlr_closed
theorem c3758trl_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758trl.values = true := by
  decide +kernel
theorem c3758trr_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758trr.values = true := by
  decide +kernel
theorem c3758tr_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c3758trl c3758trr (by decide +kernel) c3758trl_closed c3758trr_closed
theorem c3758t_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780516406981) c3758tl c3758tr (by decide +kernel) c3758tl_closed c3758tr_closed
noncomputable def c3758 : VerifiedNonhalting4 := ⟨c3758M,
  GhostNGram.check_neverHalts c3758M c3758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3758t_closed)⟩
noncomputable def c3759M : Machine 4 := unpackMachine4 15276941477
noncomputable def c3759tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6ead2812c67baadfb1f19eeab7ec0000000ca04b1980037ec00000000600b7c80001807df20000601f1980037ec
noncomputable def c3759tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26f8eeabdcd000b55eeb16337d57bac50163baaf734b19af755bd0000bdd5a54b198f755bd7c663dd56f5f19af755bd
noncomputable def c3759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16209557) c3759tll c3759tlr
noncomputable def c3759trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2337af758ae000a001ee9a3378007ba68cde3dd62b8002800048e8cde01eeb7405b8003de59bee000f796337800048e
noncomputable def c3759trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26f8d57b9d7016201ee75e6f8807b9d7016355ee75c05b8000c9f000abdd62d805480003839bd20000e0e6fb8000c9f
noncomputable def c3759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687298742) c3759trl c3759trr
noncomputable def c3759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671595229) c3759tl c3759tr
noncomputable def c3759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155ec03daf751eebbaac0018000), (unpackWindows 9 3 5 0x4df7016ef8ccb19cdf1016319bc0028000), c3759t⟩
theorem c3759tll_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759tll.values = true := by
  decide +kernel
theorem c3759tlr_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759tlr.values = true := by
  decide +kernel
theorem c3759tl_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16209557) c3759tll c3759tlr (by decide +kernel) c3759tll_closed c3759tlr_closed
theorem c3759trl_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759trl.values = true := by
  decide +kernel
theorem c3759trr_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759trr.values = true := by
  decide +kernel
theorem c3759tr_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687298742) c3759trl c3759trr (by decide +kernel) c3759trl_closed c3759trr_closed
theorem c3759t_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671595229) c3759tl c3759tr (by decide +kernel) c3759tl_closed c3759tr_closed
noncomputable def c3759 : VerifiedNonhalting4 := ⟨c3759M,
  GhostNGram.check_neverHalts c3759M c3759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3759t_closed)⟩
noncomputable def c3760M : Machine 4 := unpackMachine4 15276949237
noncomputable def c3760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf133f7cfdf0300f100c3030f0c0cf1
noncomputable def c3760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffe33fbcfe0ffbffe
noncomputable def c3760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3760tl c3760tr
noncomputable def c3760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3760t⟩
theorem c3760tl_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tl.values = true := by
  decide +kernel
theorem c3760tr_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tr.values = true := by
  decide +kernel
theorem c3760t_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3760tl c3760tr (by decide +kernel) c3760tl_closed c3760tr_closed
noncomputable def c3760 : VerifiedNonhalting4 := ⟨c3760M,
  GhostNGram.check_neverHalts c3760M c3760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3760t_closed)⟩
noncomputable def c3761M : Machine 4 := unpackMachine4 15276949337
noncomputable def c3761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4c0c00c3c300033c0c
noncomputable def c3761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3761tl c3761tr
noncomputable def c3761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3761t⟩
theorem c3761tl_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761tl.values = true := by
  decide +kernel
theorem c3761tr_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761tr.values = true := by
  decide +kernel
theorem c3761t_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3761tl c3761tr (by decide +kernel) c3761tl_closed c3761tr_closed
noncomputable def c3761 : VerifiedNonhalting4 := ⟨c3761M,
  GhostNGram.check_neverHalts c3761M c3761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3761t_closed)⟩
noncomputable def c3762M : Machine 4 := unpackMachine4 15276949357
noncomputable def c3762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cfdf3f4c3e03c4c3d00c3c30f033c3d
noncomputable def c3762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3762tl c3762tr
noncomputable def c3762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3762t⟩
theorem c3762tl_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762tl.values = true := by
  decide +kernel
theorem c3762tr_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762tr.values = true := by
  decide +kernel
theorem c3762t_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3762tl c3762tr (by decide +kernel) c3762tl_closed c3762tr_closed
noncomputable def c3762 : VerifiedNonhalting4 := ⟨c3762M,
  GhostNGram.check_neverHalts c3762M c3762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3762t_closed)⟩
noncomputable def c3763M : Machine 4 := unpackMachine4 15276949377
noncomputable def c3763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcfd30f80f100c3c30f030cfd
noncomputable def c3763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3763tl c3763tr
noncomputable def c3763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3763t⟩
theorem c3763tl_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tl.values = true := by
  decide +kernel
theorem c3763tr_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tr.values = true := by
  decide +kernel
theorem c3763t_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3763tl c3763tr (by decide +kernel) c3763tl_closed c3763tr_closed
noncomputable def c3763 : VerifiedNonhalting4 := ⟨c3763M,
  GhostNGram.check_neverHalts c3763M c3763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3763t_closed)⟩
noncomputable def c3764M : Machine 4 := unpackMachine4 15276949397
noncomputable def c3764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbcfd30f80f100c3c30f030cfd
noncomputable def c3764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330ff8ffefff8c3f
noncomputable def c3764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3764tl c3764tr
noncomputable def c3764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3764t⟩
theorem c3764tl_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tl.values = true := by
  decide +kernel
theorem c3764tr_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tr.values = true := by
  decide +kernel
theorem c3764t_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3764tl c3764tr (by decide +kernel) c3764tl_closed c3764tr_closed
noncomputable def c3764 : VerifiedNonhalting4 := ⟨c3764M,
  GhostNGram.check_neverHalts c3764M c3764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3764t_closed)⟩
noncomputable def c3765M : Machine 4 := unpackMachine4 15276949437
noncomputable def c3765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3765t⟩
theorem c3765t_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765t.values = true := by
  decide +kernel
noncomputable def c3765 : VerifiedNonhalting4 := ⟨c3765M,
  GhostNGram.check_neverHalts c3765M c3765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3765t_closed)⟩
noncomputable def c3766M : Machine 4 := unpackMachine4 15276949497
noncomputable def c3766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3766t⟩
theorem c3766t_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766t.values = true := by
  decide +kernel
noncomputable def c3766 : VerifiedNonhalting4 := ⟨c3766M,
  GhostNGram.check_neverHalts c3766M c3766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3766t_closed)⟩
noncomputable def c3767M : Machine 4 := unpackMachine4 15276949537
noncomputable def c3767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c3767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe30f8cfe0ffbc33
noncomputable def c3767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3767tl c3767tr
noncomputable def c3767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3767t⟩
theorem c3767tl_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767tl.values = true := by
  decide +kernel
theorem c3767tr_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767tr.values = true := by
  decide +kernel
theorem c3767t_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3767tl c3767tr (by decide +kernel) c3767tl_closed c3767tr_closed
noncomputable def c3767 : VerifiedNonhalting4 := ⟨c3767M,
  GhostNGram.check_neverHalts c3767M c3767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3767t_closed)⟩
noncomputable def c3768M : Machine 4 := unpackMachine4 15276949557
noncomputable def c3768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3768t⟩
theorem c3768t_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768t.values = true := by
  decide +kernel
noncomputable def c3768 : VerifiedNonhalting4 := ⟨c3768M,
  GhostNGram.check_neverHalts c3768M c3768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3768t_closed)⟩
noncomputable def c3769M : Machine 4 := unpackMachine4 15276949577
noncomputable def c3769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3769t⟩
theorem c3769t_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769t.values = true := by
  decide +kernel
noncomputable def c3769 : VerifiedNonhalting4 := ⟨c3769M,
  GhostNGram.check_neverHalts c3769M c3769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3769t_closed)⟩
noncomputable def c3770M : Machine 4 := unpackMachine4 15276949597
noncomputable def c3770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3770t⟩
theorem c3770t_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770t.values = true := by
  decide +kernel
noncomputable def c3770 : VerifiedNonhalting4 := ⟨c3770M,
  GhostNGram.check_neverHalts c3770M c3770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3770t_closed)⟩
noncomputable def c3771M : Machine 4 := unpackMachine4 15276957237
noncomputable def c3771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4ccc00c3c30c033ccc
noncomputable def c3771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3f33fbcfef0cc3ff
noncomputable def c3771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3771tl c3771tr
noncomputable def c3771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3771t⟩
theorem c3771tl_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tl.values = true := by
  decide +kernel
theorem c3771tr_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tr.values = true := by
  decide +kernel
theorem c3771t_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3771tl c3771tr (by decide +kernel) c3771tl_closed c3771tr_closed
noncomputable def c3771 : VerifiedNonhalting4 := ⟨c3771M,
  GhostNGram.check_neverHalts c3771M c3771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3771t_closed)⟩
noncomputable def c3772M : Machine 4 := unpackMachine4 15276957277
noncomputable def c3772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03f8cfdf3f703ef3300f100c3c3033330f1
noncomputable def c3772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0ccc3f33fbcfe30cfc3f
noncomputable def c3772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3772tl c3772tr
noncomputable def c3772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3772t⟩
theorem c3772tl_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772tl.values = true := by
  decide +kernel
theorem c3772tr_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772tr.values = true := by
  decide +kernel
theorem c3772t_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3772tl c3772tr (by decide +kernel) c3772tl_closed c3772tr_closed
noncomputable def c3772 : VerifiedNonhalting4 := ⟨c3772M,
  GhostNGram.check_neverHalts c3772M c3772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3772t_closed)⟩
noncomputable def c3773M : Machine 4 := unpackMachine4 15276957297
noncomputable def c3773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0c3fbc0fd3c3f7f0fd3c333f0cc000c33030fc0c000f1
noncomputable def c3773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffcf03f0cffcf3ff3cfcff3f33fffbfffe3c0cfc03f
noncomputable def c3773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3773tl c3773tr
noncomputable def c3773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3773t⟩
theorem c3773tl_closed : every (GhostNGram.checkLocal c3773M c3773S 2) c3773tl.values = true := by
  decide +kernel
theorem c3773tr_closed : every (GhostNGram.checkLocal c3773M c3773S 2) c3773tr.values = true := by
  decide +kernel
theorem c3773t_closed : every (GhostNGram.checkLocal c3773M c3773S 2) c3773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3773tl c3773tr (by decide +kernel) c3773tl_closed c3773tr_closed
noncomputable def c3773 : VerifiedNonhalting4 := ⟨c3773M,
  GhostNGram.check_neverHalts c3773M c3773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3773t_closed)⟩
noncomputable def c3774M : Machine 4 := unpackMachine4 15276957337
noncomputable def c3774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c3774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4fccfc30cccf333fcc
noncomputable def c3774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3774tll c3774tlr
noncomputable def c3774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfefff4c3e3cfbcfe
noncomputable def c3774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffff3ff3cfff3f0ffcff
noncomputable def c3774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3774trl c3774trr
noncomputable def c3774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3774tl c3774tr
noncomputable def c3774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3774t⟩
theorem c3774tll_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tll.values = true := by
  decide +kernel
theorem c3774tlr_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tlr.values = true := by
  decide +kernel
theorem c3774tl_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3774tll c3774tlr (by decide +kernel) c3774tll_closed c3774tlr_closed
theorem c3774trl_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774trl.values = true := by
  decide +kernel
theorem c3774trr_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774trr.values = true := by
  decide +kernel
theorem c3774tr_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3774trl c3774trr (by decide +kernel) c3774trl_closed c3774trr_closed
theorem c3774t_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3774tl c3774tr (by decide +kernel) c3774tl_closed c3774tr_closed
noncomputable def c3774 : VerifiedNonhalting4 := ⟨c3774M,
  GhostNGram.check_neverHalts c3774M c3774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3774t_closed)⟩
noncomputable def c3775M : Machine 4 := unpackMachine4 15276957377
noncomputable def c3775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcfbc3ef3f4c3e0cfbccc03c7c0c00c3c303330cfd
noncomputable def c3775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc3333ccffef3f83fefffbcf3
noncomputable def c3775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3775tl c3775tr
noncomputable def c3775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3775t⟩
theorem c3775tl_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tl.values = true := by
  decide +kernel
theorem c3775tr_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tr.values = true := by
  decide +kernel
theorem c3775t_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3775tl c3775tr (by decide +kernel) c3775tl_closed c3775tr_closed
noncomputable def c3775 : VerifiedNonhalting4 := ⟨c3775M,
  GhostNGram.check_neverHalts c3775M c3775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3775t_closed)⟩
noncomputable def c3776M : Machine 4 := unpackMachine4 15276957437
noncomputable def c3776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3333fbcfef0ffcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3776t⟩
theorem c3776t_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776t.values = true := by
  decide +kernel
noncomputable def c3776 : VerifiedNonhalting4 := ⟨c3776M,
  GhostNGram.check_neverHalts c3776M c3776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3776t_closed)⟩
noncomputable def c3777M : Machine 4 := unpackMachine4 15276957477
noncomputable def c3777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3333fbcfef0fcc3e33f7cfdf3f0030f0c0cfc03c7c3e
noncomputable def c3777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3777t⟩
theorem c3777t_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777t.values = true := by
  decide +kernel
noncomputable def c3777 : VerifiedNonhalting4 := ⟨c3777M,
  GhostNGram.check_neverHalts c3777M c3777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3777t_closed)⟩
noncomputable def c3778M : Machine 4 := unpackMachine4 15276957497
noncomputable def c3778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3ff3f40f133f4cfc00c3c30f3f0c3e
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3778t⟩
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778t.values = true := by
  decide +kernel
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 15276957537
noncomputable def c3779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3ff3fc3fff3f8ffef3f4c3e33fbc33
noncomputable def c3779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3779tl c3779tr
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3779t⟩
theorem c3779tl_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tl.values = true := by
  decide +kernel
theorem c3779tr_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tr.values = true := by
  decide +kernel
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3779tl c3779tr (by decide +kernel) c3779tl_closed c3779tr_closed
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 15276957577
noncomputable def c3780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f4c3e33f3cfc00c3c30f0f00f1
noncomputable def c3780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f0ff8ffefff8cff
noncomputable def c3780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3780tl c3780tr
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3780t⟩
theorem c3780tl_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tl.values = true := by
  decide +kernel
theorem c3780tr_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tr.values = true := by
  decide +kernel
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3780tl c3780tr (by decide +kernel) c3780tl_closed c3780tr_closed
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 15276957597
noncomputable def c3781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3ff3f40f133f4cfc00c3c30f3f0c3e
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3781t⟩
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  decide +kernel
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 16557765337
noncomputable def c3782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f30f8cfef3fbc3103c4c0c00c000cf033c02
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3782t⟩
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  decide +kernel
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 16557765377
noncomputable def c3783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330ffcfe03f8cfe30ccc3ef00803ef0c40303033c0c03c7c3e
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3783t⟩
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783t.values = true := by
  decide +kernel
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 16557765397
noncomputable def c3784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cccfef3f803ff00bc3103c7c0c00c0c0c30c4c3e
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3784t⟩
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784t.values = true := by
  decide +kernel
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 16557765577
noncomputable def c3785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3785t⟩
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785t.values = true := by
  decide +kernel
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 16558621217
noncomputable def c3786tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a7c985400033546152df201c98540003e4c2810001aa30a040003df26152df20000a04058b34f7c801632669f40058bdef7c80000000060325380001800163a7bdf200000003281
noncomputable def c3786tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x558000483016e000329c002e9f28b2000a0026eb8002bdf28b2000acd522c805b8e4cd65be4a0000e08002b34f945000af7be514002e9ef945000b266a974002800058e
noncomputable def c3786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3269141215517) c3786tl c3786tr
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126699aa69f27be401c99a7e9ef7bde39300018000), (unpackWindows 5 3 5 0x16f9016f7c940028000), c3786t⟩
theorem c3786tl_closed : every (GhostNGram.checkLocal c3786M c3786S 2) c3786tl.values = true := by
  decide +kernel
theorem c3786tr_closed : every (GhostNGram.checkLocal c3786M c3786S 2) c3786tr.values = true := by
  decide +kernel
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 2) c3786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3269141215517) c3786tl c3786tr (by decide +kernel) c3786tl_closed c3786tr_closed
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 16558629217
noncomputable def c3787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3ef0c8c3ef0fbc0d3337c3100c3c3003c7ccd
noncomputable def c3787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3cfc3f3ffbffe33fbcfe0ffbc33
noncomputable def c3787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3787tl c3787tr
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3787t⟩
theorem c3787tl_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787tl.values = true := by
  decide +kernel
theorem c3787tr_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787tr.values = true := by
  decide +kernel
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3787tl c3787tr (by decide +kernel) c3787tl_closed c3787tr_closed
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 16558637217
noncomputable def c3788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4ccdf3340f100c3c30f0c4cf1
noncomputable def c3788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc33f0f8cfef3fbc3f
noncomputable def c3788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3788tl c3788tr
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3788t⟩
theorem c3788tl_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788tl.values = true := by
  decide +kernel
theorem c3788tr_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788tr.values = true := by
  decide +kernel
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3788tl c3788tr (by decide +kernel) c3788tl_closed c3788tr_closed
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 16558701217
noncomputable def c3789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c3789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfef0c8c3e33f8ffe
noncomputable def c3789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3789tl c3789tr
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3789t⟩
theorem c3789tl_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789tl.values = true := by
  decide +kernel
theorem c3789tr_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789tr.values = true := by
  decide +kernel
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3789tl c3789tr (by decide +kernel) c3789tl_closed c3789tr_closed
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 16558709217
noncomputable def c3790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c3790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3790tl c3790tr
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3790t⟩
theorem c3790tl_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790tl.values = true := by
  decide +kernel
theorem c3790tr_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790tr.values = true := by
  decide +kernel
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3790tl c3790tr (by decide +kernel) c3790tl_closed c3790tr_closed
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 16558717217
noncomputable def c3791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3ff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3791t⟩
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  decide +kernel
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 16559365337
noncomputable def c3792tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001490ca0405bc9f2d64000af96a97005b80f2d642df20000a04b7c9e4f9342df2f93e4d0b7c8007914000000006000006a9218000012d524500029e5aa5c
noncomputable def c3792tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16f2d5331c055cb548cbbe5b27c9fa80558000483016e000329c0028009bae000baa46eb8002800058e2df2f969b46f928000382000baa4963af9680f27ea
noncomputable def c3792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789366286033) c3792tl c3792tr
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f2d1e5a96a9aa4a4f900f27c9e793c0038000), (unpackWindows 4 3 5 0x2df202dc0028000), c3792t⟩
theorem c3792tl_closed : every (GhostNGram.checkLocal c3792M c3792S 2) c3792tl.values = true := by
  decide +kernel
theorem c3792tr_closed : every (GhostNGram.checkLocal c3792M c3792S 2) c3792tr.values = true := by
  decide +kernel
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 2) c3792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789366286033) c3792tl c3792tr (by decide +kernel) c3792tl_closed c3792tr_closed
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
noncomputable def c3793M : Machine 4 := unpackMachine4 16559365397
noncomputable def c3793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cf1f3c7c3100c0cccf3300f1
noncomputable def c3793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc33f0f8cfef3fbc3f
noncomputable def c3793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3793tl c3793tr
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3793t⟩
theorem c3793tl_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793tl.values = true := by
  decide +kernel
theorem c3793tr_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793tr.values = true := by
  decide +kernel
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3793tl c3793tr (by decide +kernel) c3793tl_closed c3793tr_closed
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 17837765297
noncomputable def c3794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023c33f0c03c7c0c00c0330303030c
noncomputable def c3794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f8fc2330bcc20f0bfc2
noncomputable def c3794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c3794tll c3794tlr
noncomputable def c3794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cf333fccfffe33fbcfe3ffb033
noncomputable def c3794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f3cc3f3cfcfc3f
noncomputable def c3794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3794trl c3794trr
noncomputable def c3794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3794tl c3794tr
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3794t⟩
theorem c3794tll_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tll.values = true := by
  decide +kernel
theorem c3794tlr_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tlr.values = true := by
  decide +kernel
theorem c3794tl_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c3794tll c3794tlr (by decide +kernel) c3794tll_closed c3794tlr_closed
theorem c3794trl_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794trl.values = true := by
  decide +kernel
theorem c3794trr_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794trr.values = true := by
  decide +kernel
theorem c3794tr_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3794trl c3794trr (by decide +kernel) c3794trl_closed c3794trr_closed
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3794tl c3794tr (by decide +kernel) c3794tl_closed c3794tr_closed
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 17837765337
noncomputable def c3795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fcc3e33fbcfef0300f100c000c3033c02
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3795t⟩
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795t.values = true := by
  decide +kernel
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 17837765377
noncomputable def c3796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3ff3f80fe33f8c3330fbc0200fbc0c00c0c0c03c7c3e
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3796t⟩
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796t.values = true := by
  decide +kernel
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 17837765397
noncomputable def c3797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e030bcc23c08c02f00bf02fc33c0c3c3000c00c033030300f1
noncomputable def c3797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fff3f00fff33f3ccc3f00ccffefff8cfe3cfbf3ef3fbc33
noncomputable def c3797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3797tl c3797tr
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3797t⟩
theorem c3797tl_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797tl.values = true := by
  decide +kernel
theorem c3797tr_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797tr.values = true := by
  decide +kernel
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3797tl c3797tr (by decide +kernel) c3797tl_closed c3797tr_closed
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 17837765537
noncomputable def c3798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c3798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfef008c3ef0f8ffe
noncomputable def c3798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3798tl c3798tr
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3798t⟩
theorem c3798tl_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tl.values = true := by
  decide +kernel
theorem c3798tr_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tr.values = true := by
  decide +kernel
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3798tl c3798tr (by decide +kernel) c3798tl_closed c3798tr_closed
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 17837765577
noncomputable def c3799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfef0cfc0230fbc3c00c0c3c03c40fe
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3799t⟩
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799t.values = true := by
  decide +kernel
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 17837765597
noncomputable def c3800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffcfef0cc0fff0fbc0230fbc3c00c0c3c03c4cfe
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3800t⟩
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800t.values = true := by
  decide +kernel
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 17838621217
noncomputable def c3801tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4b546152df2000e4740003df26150000f930a040006a8c2810001a7c9854058cb4f7c801623969f40058bdef7c800000000602f9380001800163a7bdf200000003281
noncomputable def c3801tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156000120c05b8000ca7000af7ca2c8002e9f28b2000b2d522c8b7c8000382000a00016380028e5aa5d000ba7be514002cb4f945016e01cb5940028009bae
noncomputable def c3801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736033093) c3801tl c3801tr
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x72d4b54d3e4f7c80394b4fd3def7bc0018000), (unpackWindows 4 3 5 0x2df202dc0028000), c3801t⟩
theorem c3801tl_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tl.values = true := by
  decide +kernel
theorem c3801tr_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tr.values = true := by
  decide +kernel
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736033093) c3801tl c3801tr (by decide +kernel) c3801tl_closed c3801tr_closed
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
noncomputable def c3802M : Machine 4 := unpackMachine4 17838629217
noncomputable def c3802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8c3ef0f833e3337ccd00c3c3003c7c32
noncomputable def c3802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3802tl c3802tr
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3802t⟩
theorem c3802tl_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tl.values = true := by
  decide +kernel
theorem c3802tr_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tr.values = true := by
  decide +kernel
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3802tl c3802tr (by decide +kernel) c3802tl_closed c3802tr_closed
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 17838701217
noncomputable def c3803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c3803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c3803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3803tl c3803tr
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3803t⟩
theorem c3803tl_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tl.values = true := by
  decide +kernel
theorem c3803tr_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tr.values = true := by
  decide +kernel
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3803tl c3803tr (by decide +kernel) c3803tl_closed c3803tr_closed
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 17838709217
noncomputable def c3804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc3230f8cfd00c3c3003c7cfd
noncomputable def c3804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3804tl c3804tr
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3804t⟩
theorem c3804tl_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tl.values = true := by
  decide +kernel
theorem c3804tr_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tr.values = true := by
  decide +kernel
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3804tl c3804tr (by decide +kernel) c3804tl_closed c3804tr_closed
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 17838717217
noncomputable def c3805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3805t⟩
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805t.values = true := by
  decide +kernel
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 17839365337
noncomputable def c3806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbf32f3c80f13f33fccf0c8ccc3c33f0cf0300300030c0c0c33ccc
noncomputable def c3806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ffffbcfe3ffbf3ef0f8f3e33fbc33
noncomputable def c3806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3806tl c3806tr
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3806t⟩
theorem c3806tl_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806tl.values = true := by
  decide +kernel
theorem c3806tr_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806tr.values = true := by
  decide +kernel
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3806tl c3806tr (by decide +kernel) c3806tl_closed c3806tr_closed
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
noncomputable def c3807M : Machine 4 := unpackMachine4 17839365377
noncomputable def c3807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbc3e0cf8f3e03c7c3200c0cccf330c3e
noncomputable def c3807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3807tl c3807tr
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3807t⟩
theorem c3807tl_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807tl.values = true := by
  decide +kernel
theorem c3807tr_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807tr.values = true := by
  decide +kernel
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3807tl c3807tr (by decide +kernel) c3807tl_closed c3807tr_closed
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 17839365397
noncomputable def c3808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff33ccc00c03f033303cc
noncomputable def c3808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffc8cf2f0cbf3203cbcf2
noncomputable def c3808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3808tll c3808tlr
noncomputable def c3808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfffef0cfcfe3cfbf3e33f8ffe
noncomputable def c3808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33ff3cfff3f0fcf3f
noncomputable def c3808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3808trl c3808trr
noncomputable def c3808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3808tl c3808tr
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3808t⟩
theorem c3808tll_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tll.values = true := by
  decide +kernel
theorem c3808tlr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tlr.values = true := by
  decide +kernel
theorem c3808tl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3808tll c3808tlr (by decide +kernel) c3808tll_closed c3808tlr_closed
theorem c3808trl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808trl.values = true := by
  decide +kernel
theorem c3808trr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808trr.values = true := by
  decide +kernel
theorem c3808tr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3808trl c3808trr (by decide +kernel) c3808trl_closed c3808trr_closed
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3808tl c3808tr (by decide +kernel) c3808tl_closed c3808tr_closed
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 17839365537
noncomputable def c3809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c3809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3809tl c3809tr
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3809t⟩
theorem c3809tl_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tl.values = true := by
  decide +kernel
theorem c3809tr_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tr.values = true := by
  decide +kernel
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3809tl c3809tr (by decide +kernel) c3809tl_closed c3809tr_closed
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 17839365577
noncomputable def c3810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfe30fbc3e03c403033f3cfcf0cbcfe
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3810t⟩
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  decide +kernel
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 17839365597
noncomputable def c3811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff3fbc330fffc3230fbcfc00c0cfc03c4cfe
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3811t⟩
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811t.values = true := by
  decide +kernel
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 21676853257
noncomputable def c3812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c03730d3cc0ccc00c0c300cc0fcc
noncomputable def c3812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fff3f3ffbc3330f8f3e33fbf33
noncomputable def c3812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3812tl c3812tr
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3812t⟩
theorem c3812tl_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tl.values = true := by
  decide +kernel
theorem c3812tr_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tr.values = true := by
  decide +kernel
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3812tl c3812tr (by decide +kernel) c3812tl_closed c3812tr_closed
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3813M : Machine 4 := unpackMachine4 21676813297
noncomputable def c3813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ffc3ff0ccc3e33f803f0fc4ccc03c4cf000c00f003303cd
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3813t⟩
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813t.values = true := by
  decide +kernel
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 21676853297
noncomputable def c3814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe0f34c3e3cf8ccc3f30cf000c03303fc00f1
noncomputable def c3814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fffffff3fc3ffcffc0ffc3ffccfcf3ffcf33f
noncomputable def c3814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3814tl c3814tr
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3814t⟩
theorem c3814tl_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tl.values = true := by
  decide +kernel
theorem c3814tr_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tr.values = true := by
  decide +kernel
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3814tl c3814tr (by decide +kernel) c3814tl_closed c3814tr_closed
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 21676893297
noncomputable def c3815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef0cf03f03c43fd00c0cf03330c3e
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3815t⟩
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815t.values = true := by
  decide +kernel
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 21676805337
noncomputable def c3816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3e3cf8fcc00c030c33300f1
noncomputable def c3816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3816tl c3816tr
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3816t⟩
theorem c3816tl_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816tl.values = true := by
  decide +kernel
theorem c3816tr_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816tr.values = true := by
  decide +kernel
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3816tl c3816tr (by decide +kernel) c3816tl_closed c3816tr_closed
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 21676813357
noncomputable def c3817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e33fbc3303c43f100c00f0333030d
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3817t⟩
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817t.values = true := by
  decide +kernel
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 21676821357
noncomputable def c3818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef0cc30d00c0ccc03c4c3e
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3818t⟩
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818t.values = true := by
  decide +kernel
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 21676853357
noncomputable def c3819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3e3cf80f100c0ccc3f3030d
noncomputable def c3819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3819tl c3819tr
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3819t⟩
theorem c3819tl_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tl.values = true := by
  decide +kernel
theorem c3819tr_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tr.values = true := by
  decide +kernel
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3819tl c3819tr (by decide +kernel) c3819tl_closed c3819tr_closed
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 21676893357
noncomputable def c3820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e33fbc3303c433d00c0cf033303fd
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3820t⟩
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820t.values = true := by
  decide +kernel
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 21676901357
noncomputable def c3821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc33f0fbf3d30f8cfe0cf4cf1f3c7ccc00c0ccc03c4f3d
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3821t⟩
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821t.values = true := by
  decide +kernel
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 21676933357
noncomputable def c3822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc433d30f8fcc00c00f033300f1
noncomputable def c3822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf33ffbc33fccfff3
noncomputable def c3822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3822tl c3822tr
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3822t⟩
theorem c3822tl_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tl.values = true := by
  decide +kernel
theorem c3822tr_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tr.values = true := by
  decide +kernel
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3822tl c3822tr (by decide +kernel) c3822tl_closed c3822tr_closed
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
noncomputable def c3823M : Machine 4 := unpackMachine4 21676941357
noncomputable def c3823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3e3cf80f100c0ccc3f3033d
noncomputable def c3823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3823tl c3823tr
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3823t⟩
theorem c3823tl_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tl.values = true := by
  decide +kernel
theorem c3823tr_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tr.values = true := by
  decide +kernel
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3823tl c3823tr (by decide +kernel) c3823tl_closed c3823tr_closed
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 21677125377
noncomputable def c3824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f830230f833e3f300f100c0ccc0f303f1
noncomputable def c3824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcff33ffbc3333cfc3f
noncomputable def c3824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3824tl c3824tr
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3824t⟩
theorem c3824tl_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tl.values = true := by
  decide +kernel
theorem c3824tr_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tr.values = true := by
  decide +kernel
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3824tl c3824tr (by decide +kernel) c3824tl_closed c3824tr_closed
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 21677445377
noncomputable def c3825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff8c3e0c083c20cf8fcc03c4ccc00c03f00f303f1
noncomputable def c3825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcff3f0fccf3f0cc0f30fcc0ff
noncomputable def c3825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3825tl c3825tr
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3825t⟩
theorem c3825tl_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tl.values = true := by
  decide +kernel
theorem c3825tr_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tr.values = true := by
  decide +kernel
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3825tl c3825tr (by decide +kernel) c3825tl_closed c3825tr_closed
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 21677765377
noncomputable def c3826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe0cf8f3e33f80f10c083cc00c0ccc3f30c3e
noncomputable def c3826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfff3fccccf3f3cfc3f
noncomputable def c3826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3826tl c3826tr
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3826t⟩
theorem c3826tl_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tl.values = true := by
  decide +kernel
theorem c3826tr_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tr.values = true := by
  decide +kernel
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3826tl c3826tr (by decide +kernel) c3826tl_closed c3826tr_closed
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 21678245377
noncomputable def c3827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff8f3e30f833e33f80f10c083cc00c0ccc3f300c2
noncomputable def c3827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3ffcf33fcff33f0cc33333cfff3
noncomputable def c3827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3827tl c3827tr
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3827t⟩
theorem c3827tl_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tl.values = true := by
  decide +kernel
theorem c3827tr_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tr.values = true := by
  decide +kernel
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3827tl c3827tr (by decide +kernel) c3827tl_closed c3827tr_closed
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 21678725377
noncomputable def c3828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e30f8ff10ccbc3e03c4fccff33ccc00c0ccc0f30cf1
noncomputable def c3828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffff3f0ffcfff3cfc3333ccffef3f83fefff8ff3
noncomputable def c3828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3828tl c3828tr
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3828t⟩
theorem c3828tl_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tl.values = true := by
  decide +kernel
theorem c3828tr_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tr.values = true := by
  decide +kernel
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3828tl c3828tr (by decide +kernel) c3828tl_closed c3828tr_closed
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 21679365377
noncomputable def c3829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff833e0cc8c3e3cf8fcc03c4ccc00c00f00f303f1
noncomputable def c3829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3ffcccf3f0cff33f3cfc3f
noncomputable def c3829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3829tl c3829tr
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3829t⟩
theorem c3829tl_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tl.values = true := by
  decide +kernel
theorem c3829tr_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tr.values = true := by
  decide +kernel
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3829tl c3829tr (by decide +kernel) c3829tl_closed c3829tr_closed
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 21679525377
noncomputable def c3830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe0cf8f3e33f80f10cc83cc00c0ccc3f30c3e
noncomputable def c3830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfff3fccccf3f3cfc3f
noncomputable def c3830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3830tl c3830tr
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3830t⟩
theorem c3830tl_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tl.values = true := by
  decide +kernel
theorem c3830tr_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tr.values = true := by
  decide +kernel
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3830tl c3830tr (by decide +kernel) c3830tl_closed c3830tr_closed
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 21679845377
noncomputable def c3831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff8f3e30f833e33f80f10cc83cc00c0ccc3f303f2
noncomputable def c3831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fc3f33fcccf3fccc0f3f3cfff3
noncomputable def c3831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3831tl c3831tr
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3831t⟩
theorem c3831tl_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tl.values = true := by
  decide +kernel
theorem c3831tr_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tr.values = true := by
  decide +kernel
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3831tl c3831tr (by decide +kernel) c3831tl_closed c3831tr_closed
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 21676805397
noncomputable def c3832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc4c3e3cf8fcc00c00f033300f1
noncomputable def c3832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3832tl c3832tr
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3832t⟩
theorem c3832tl_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tl.values = true := by
  decide +kernel
theorem c3832tr_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tr.values = true := by
  decide +kernel
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3832tl c3832tr (by decide +kernel) c3832tl_closed c3832tr_closed
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 21676869437
noncomputable def c3833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf8ccdfff00f1f337cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cfcf3f0fcffefffbcfefcf8cfe0ffbc33
noncomputable def c3833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3833tl c3833tr
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3833t⟩
theorem c3833tl_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tl.values = true := by
  decide +kernel
theorem c3833tr_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tr.values = true := by
  decide +kernel
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3833tl c3833tr (by decide +kernel) c3833tl_closed c3833tr_closed
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 21676877437
noncomputable def c3834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c3834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffc03f0cfcf3f3ffc
noncomputable def c3834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3834tll c3834tlr
noncomputable def c3834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefff8f3e3f37fcd30f8cfe
noncomputable def c3834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33ff3cfff3f0fcf3f
noncomputable def c3834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3834trl c3834trr
noncomputable def c3834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3834tl c3834tr
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3834t⟩
theorem c3834tll_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tll.values = true := by
  decide +kernel
theorem c3834tlr_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tlr.values = true := by
  decide +kernel
theorem c3834tl_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3834tll c3834tlr (by decide +kernel) c3834tll_closed c3834tlr_closed
theorem c3834trl_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834trl.values = true := by
  decide +kernel
theorem c3834trr_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834trr.values = true := by
  decide +kernel
theorem c3834tr_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3834trl c3834trr (by decide +kernel) c3834trl_closed c3834trr_closed
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3834tl c3834tr (by decide +kernel) c3834tl_closed c3834tr_closed
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 21676949437
noncomputable def c3835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c3835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff0ff8ffe30f8cfef3fbffe
noncomputable def c3835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3835tl c3835tr
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3835t⟩
theorem c3835tl_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tl.values = true := by
  decide +kernel
theorem c3835tr_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tr.values = true := by
  decide +kernel
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3835tl c3835tr (by decide +kernel) c3835tl_closed c3835tr_closed
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 21676957437
noncomputable def c3836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3ff3fc3fff3f8ffef3f4c3e33fbc33
noncomputable def c3836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3836tl c3836tr
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3836t⟩
theorem c3836tl_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tl.values = true := by
  decide +kernel
theorem c3836tr_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tr.values = true := by
  decide +kernel
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3836tl c3836tr (by decide +kernel) c3836tl_closed c3836tr_closed
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 21676877457
noncomputable def c3837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0ccc3e33f803f30340f10fc40fc00c00f033f3c0d
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3837t⟩
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  decide +kernel
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 21676957457
noncomputable def c3838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff43f1f0f4cfd0ff0ffc00c03f033f00f1
noncomputable def c3838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f30f8cfe3ff8cff
noncomputable def c3838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3838tl c3838tr
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3838t⟩
theorem c3838tl_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tl.values = true := by
  decide +kernel
theorem c3838tr_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tr.values = true := by
  decide +kernel
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3838tl c3838tr (by decide +kernel) c3838tl_closed c3838tr_closed
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 21676805537
noncomputable def c3839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cccfe3ffbc3f0fc4ffc03c4cfc00c03f00ff0c3e
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3839t⟩
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  decide +kernel
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 21677445577
noncomputable def c3840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f10f08c3e0ff0ffc00c03f033f00f1
noncomputable def c3840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbc33f0fccff
noncomputable def c3840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3840tl c3840tr
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3840t⟩
theorem c3840tl_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tl.values = true := by
  decide +kernel
theorem c3840tr_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tr.values = true := by
  decide +kernel
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3840tl c3840tr (by decide +kernel) c3840tl_closed c3840tr_closed
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 21677765577
noncomputable def c3841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ff83c230f8f3e0ff0ffc00c033033f00f1
noncomputable def c3841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c3841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3841tl c3841tr
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3841t⟩
theorem c3841tl_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tl.values = true := by
  decide +kernel
theorem c3841tr_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tr.values = true := by
  decide +kernel
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3841tl c3841tr (by decide +kernel) c3841tl_closed c3841tr_closed
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 21678245577
noncomputable def c3842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ff83c230f8f3e3ff00f100c0cfc0ff00c2
noncomputable def c3842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff3f0cc333fccfc3f
noncomputable def c3842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3842tl c3842tr
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3842t⟩
theorem c3842tl_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tl.values = true := by
  decide +kernel
theorem c3842tr_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tr.values = true := by
  decide +kernel
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3842tl c3842tr (by decide +kernel) c3842tl_closed c3842tr_closed
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 21679365577
noncomputable def c3843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10fc83fc00c03f033f0ffc
noncomputable def c3843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3843tl c3843tr
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3843t⟩
theorem c3843tl_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843tl.values = true := by
  decide +kernel
theorem c3843tr_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843tr.values = true := by
  decide +kernel
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3843tl c3843tr (by decide +kernel) c3843tl_closed c3843tr_closed
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 21679525577
noncomputable def c3844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f10fc8ffc00c0cfc0ff00f1
noncomputable def c3844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3844tl c3844tr
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3844t⟩
theorem c3844tl_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tl.values = true := by
  decide +kernel
theorem c3844tr_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tr.values = true := by
  decide +kernel
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3844tl c3844tr (by decide +kernel) c3844tl_closed c3844tr_closed
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 21679845577
noncomputable def c3845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f30ffbc33f0fc3f230f83fc00c0cfc03c4cfe
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3845t⟩
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  decide +kernel
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 21676805597
noncomputable def c3846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffef0cfcff30f80f10fc4cfc00c03f03ff0cfe
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3846t⟩
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  decide +kernel
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 22956853257
noncomputable def c3847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef0ccccd00c030c03c4c3e
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3847t⟩
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  decide +kernel
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 22956853457
noncomputable def c3848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc33f0fbccd30f8cfef3c40f133c4f3c00c033cfcf0ccd
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3848t⟩
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  decide +kernel
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 22957021217
noncomputable def c3849tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c70f000c3030ccc33f0
noncomputable def c3849tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3337c0dffc400d303430d
noncomputable def c3849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3849tll c3849tlr
noncomputable def c3849trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3eff34c023c0bc3e
noncomputable def c3849trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3fffbc33fccfff3
noncomputable def c3849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3849trl c3849trr
noncomputable def c3849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3849tl c3849tr
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3849t⟩
theorem c3849tll_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tll.values = true := by
  decide +kernel
theorem c3849tlr_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tlr.values = true := by
  decide +kernel
theorem c3849tl_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3849tll c3849tlr (by decide +kernel) c3849tll_closed c3849tlr_closed
theorem c3849trl_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849trl.values = true := by
  decide +kernel
theorem c3849trr_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849trr.values = true := by
  decide +kernel
theorem c3849tr_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3849trl c3849trr (by decide +kernel) c3849trl_closed c3849trr_closed
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3849tl c3849tr (by decide +kernel) c3849tl_closed c3849tr_closed
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 22958621217
noncomputable def c3850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f320c34ccd3f37ff000c7f3000c3c30f3c00f1
noncomputable def c3850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3ff0cff333cf8cfe3ffbcf3
noncomputable def c3850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3850tl c3850tr
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3850t⟩
theorem c3850tl_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tl.values = true := by
  decide +kernel
theorem c3850tr_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tr.values = true := by
  decide +kernel
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3850tl c3850tr (by decide +kernel) c3850tl_closed c3850tr_closed
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 22957829217
noncomputable def c3851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe0cf8f3e33f8fcd0c08ccd00c00f10f34c3e
noncomputable def c3851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfff3fccccf3f3cfc3f
noncomputable def c3851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3851tl c3851tr
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3851t⟩
theorem c3851tl_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tl.values = true := by
  decide +kernel
theorem c3851tr_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tr.values = true := by
  decide +kernel
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3851tl c3851tr (by decide +kernel) c3851tl_closed c3851tr_closed
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 22959429217
noncomputable def c3852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff833e0cc8c3e3cf8ccd0f340f100c00f00fc4fcd
noncomputable def c3852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3ffcccf3f0cff33f3cfc3f
noncomputable def c3852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3852tl c3852tr
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3852t⟩
theorem c3852tl_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tl.values = true := by
  decide +kernel
theorem c3852tr_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tr.values = true := by
  decide +kernel
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3852tl c3852tr (by decide +kernel) c3852tl_closed c3852tr_closed
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 22956877217
noncomputable def c3853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8f3e33f8fcd00c00f13334c3e
noncomputable def c3853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ffccfcf3ffcc33f
noncomputable def c3853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3853tl c3853tr
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3853t⟩
theorem c3853tl_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tl.values = true := by
  decide +kernel
theorem c3853tr_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tr.values = true := by
  decide +kernel
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3853tl c3853tr (by decide +kernel) c3853tl_closed c3853tr_closed
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 22957909217
noncomputable def c3854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ff83c230f8f3e33f43fd00c033003c4ffd
noncomputable def c3854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c3854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3854tl c3854tr
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3854t⟩
theorem c3854tl_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tl.values = true := by
  decide +kernel
theorem c3854tr_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tr.values = true := by
  decide +kernel
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3854tl c3854tr (by decide +kernel) c3854tl_closed c3854tr_closed
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 22959509217
noncomputable def c3855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0ff4ffd0fc83f100c03f003c4cfd
noncomputable def c3855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3855tl c3855tr
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3855t⟩
theorem c3855tl_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tl.values = true := by
  decide +kernel
theorem c3855tr_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tr.values = true := by
  decide +kernel
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3855tl c3855tr (by decide +kernel) c3855tl_closed c3855tr_closed
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 22956957217
noncomputable def c3856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f3ffbc33f3fcffd30f83f100c00f133f4cfe
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3856t⟩
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856t.values = true := by
  decide +kernel
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 25516965337
noncomputable def c3857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccc3e3cf8cfe0f300f100c033003303c2
noncomputable def c3857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c3857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3857tl c3857tr
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3857t⟩
theorem c3857tl_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tl.values = true := by
  decide +kernel
theorem c3857tr_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tr.values = true := by
  decide +kernel
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3857tl c3857tr (by decide +kernel) c3857tl_closed c3857tr_closed
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 25516965537
noncomputable def c3858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc43c230f83fc00c03f003f00f1
noncomputable def c3858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3858tl c3858tr
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3858t⟩
theorem c3858tl_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858tl.values = true := by
  decide +kernel
theorem c3858tr_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858tr.values = true := by
  decide +kernel
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3858tl c3858tr (by decide +kernel) c3858tl_closed c3858tr_closed
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 25517173217
noncomputable def c3859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccc3e3cf8cfe03343cd00c033003c43c2
noncomputable def c3859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c3859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3859tl c3859tr
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3859t⟩
theorem c3859tl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tl.values = true := by
  decide +kernel
theorem c3859tr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tr.values = true := by
  decide +kernel
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3859tl c3859tr (by decide +kernel) c3859tl_closed c3859tr_closed
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 25517253217
noncomputable def c3860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0ff43c230f83f100c03f003c40fd
noncomputable def c3860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3860tl c3860tr
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3860t⟩
theorem c3860tl_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tl.values = true := by
  decide +kernel
theorem c3860tr_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tr.values = true := by
  decide +kernel
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3860tl c3860tr (by decide +kernel) c3860tl_closed c3860tr_closed
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 25517765217
noncomputable def c3861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccfe3ffbc330f08c3e00c033003c4f3e
noncomputable def c3861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f0fcfff3f0fccff
noncomputable def c3861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3861tl c3861tr
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3861t⟩
theorem c3861tl_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tl.values = true := by
  decide +kernel
theorem c3861tr_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tr.values = true := by
  decide +kernel
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3861tl c3861tr (by decide +kernel) c3861tl_closed c3861tr_closed
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 25517973217
noncomputable def c3862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff8fc230f8f3e0c34cc200c033103c43c2
noncomputable def c3862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c3862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3862tl c3862tr
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3862t⟩
theorem c3862tl_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tl.values = true := by
  decide +kernel
theorem c3862tr_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tr.values = true := by
  decide +kernel
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3862tl c3862tr (by decide +kernel) c3862tl_closed c3862tr_closed
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 25518053217
noncomputable def c3863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0f08fc230f83f10cf433100c00f003c4cc2
noncomputable def c3863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3f0cff330fcff3f
noncomputable def c3863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3863tl c3863tr
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3863t⟩
theorem c3863tl_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tl.values = true := by
  decide +kernel
theorem c3863tr_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tr.values = true := by
  decide +kernel
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3863tl c3863tr (by decide +kernel) c3863tl_closed c3863tr_closed
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 25518565277
noncomputable def c3864tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8fcc00c0cccf333fcc
noncomputable def c3864tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3f80feffcb03e30fb0fe
noncomputable def c3864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3864tll c3864tlr
noncomputable def c3864trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fcfccff3ffcfc333ffbffe30cc3f3
noncomputable def c3864trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c3864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3864trl c3864trr
noncomputable def c3864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3864tl c3864tr
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3864t⟩
theorem c3864tll_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tll.values = true := by
  decide +kernel
theorem c3864tlr_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tlr.values = true := by
  decide +kernel
theorem c3864tl_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3864tll c3864tlr (by decide +kernel) c3864tll_closed c3864tlr_closed
theorem c3864trl_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864trl.values = true := by
  decide +kernel
theorem c3864trr_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864trr.values = true := by
  decide +kernel
theorem c3864tr_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3864trl c3864trr (by decide +kernel) c3864trl_closed c3864trr_closed
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3864tl c3864tr (by decide +kernel) c3864tl_closed c3864tr_closed
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 25518565337
noncomputable def c3865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccc3e3cf8cfe3f300f100c030c33303f2
noncomputable def c3865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c3865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3865tl c3865tr
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3865t⟩
theorem c3865tl_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tl.values = true := by
  decide +kernel
theorem c3865tr_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tr.values = true := by
  decide +kernel
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3865tl c3865tr (by decide +kernel) c3865tl_closed c3865tr_closed
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 25518565477
noncomputable def c3866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe30fbc3e33f80f100c0cfc3ff03f2
noncomputable def c3866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3866tl c3866tr
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3866t⟩
theorem c3866tl_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866tl.values = true := by
  decide +kernel
theorem c3866tr_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866tr.values = true := by
  decide +kernel
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3866tl c3866tr (by decide +kernel) c3866tl_closed c3866tr_closed
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 25518565537
noncomputable def c3867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10fc83fc00c03f033f0ffc
noncomputable def c3867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c3867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3867tl c3867tr
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3867t⟩
theorem c3867tl_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tl.values = true := by
  decide +kernel
theorem c3867tr_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tr.values = true := by
  decide +kernel
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3867tl c3867tr (by decide +kernel) c3867tl_closed c3867tr_closed
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 25519365217
noncomputable def c3868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffe30f8cfe0fc40300fc00f10fcbc33
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3868t⟩
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868t.values = true := by
  decide +kernel
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 25519525217
noncomputable def c3869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff8c3e33f83f100c00f10fcbc33
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3869t⟩
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869t.values = true := by
  decide +kernel
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 2541765277
noncomputable def c3870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3e0008c3ef0cf0f133c700c00c303003c7cf1
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3870t⟩
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870t.values = true := by
  decide +kernel
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 2543365277
noncomputable def c3871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf1c3c300c00c303003c00f1
noncomputable def c3871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccff0f8cfeffc403230fbcfe
noncomputable def c3871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3871tl c3871tr
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3871t⟩
theorem c3871tl_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tl.values = true := by
  decide +kernel
theorem c3871tr_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tr.values = true := by
  decide +kernel
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3871tl c3871tr (by decide +kernel) c3871tl_closed c3871tr_closed
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 2541765377
noncomputable def c3872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3008c3ef0cc0f100c000cc030002
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3872t⟩
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  decide +kernel
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 2543365377
noncomputable def c3873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333330c03330cc03c30f000c3030ccc300c
noncomputable def c3873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332ffc4c32f0c83f103c4cf1f3c4ff1
noncomputable def c3873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3873tll c3873tlr
noncomputable def c3873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fcf8cfef3f833efcc8c3ef0f8f3e
noncomputable def c3873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f33cfcf3f03cccf
noncomputable def c3873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3873trl c3873trr
noncomputable def c3873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3873tl c3873tr
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3873t⟩
theorem c3873tll_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tll.values = true := by
  decide +kernel
theorem c3873tlr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tlr.values = true := by
  decide +kernel
theorem c3873tl_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3873tll c3873tlr (by decide +kernel) c3873tll_closed c3873tlr_closed
theorem c3873trl_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873trl.values = true := by
  decide +kernel
theorem c3873trr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873trr.values = true := by
  decide +kernel
theorem c3873tr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3873trl c3873trr (by decide +kernel) c3873trl_closed c3873trr_closed
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3873tl c3873tr (by decide +kernel) c3873tl_closed c3873tr_closed
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 2541765577
noncomputable def c3874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c3f33fc03c433c00c0330c0f333c
noncomputable def c3874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc333f08c3e3cfbf33
noncomputable def c3874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3874tl c3874tr
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3874t⟩
theorem c3874tl_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tl.values = true := by
  decide +kernel
theorem c3874tr_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tr.values = true := by
  decide +kernel
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3874tl c3874tr (by decide +kernel) c3874tl_closed c3874tr_closed
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 2543365577
noncomputable def c3875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf20fc4cf233c7ffc03c7cf1cff30fc0ff03f000c3030c0f0ffc
noncomputable def c3875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccf3ff8cfe0ff8c3e3fcbff2f0fbffe
noncomputable def c3875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3875tl c3875tr
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3875t⟩
theorem c3875tl_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tl.values = true := by
  decide +kernel
theorem c3875tr_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tr.values = true := by
  decide +kernel
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3875tl c3875tr (by decide +kernel) c3875tl_closed c3875tr_closed
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 3820837217
noncomputable def c3876tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ce73830001539ce0c05480003832ba00000e0e12800003835424000207400500ed855000000006000000003281015c0002074002800048e
noncomputable def c3876tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a003b6b2c05700076c35424001db0c0051db56c30000dab6aac0a80007937000156d4e0c0001db5517000a001dc9c00280edabb
noncomputable def c3876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57308035) c3876tl c3876tr
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55b53b6adab4076b6a7a9ce739c0038000), (unpackWindows 6 3 5 0x15090150015c00280028000), c3876t⟩
theorem c3876tl_closed : every (GhostNGram.checkLocal c3876M c3876S 2) c3876tl.values = true := by
  decide +kernel
theorem c3876tr_closed : every (GhostNGram.checkLocal c3876M c3876S 2) c3876tr.values = true := by
  decide +kernel
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 2) c3876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57308035) c3876tl c3876tr (by decide +kernel) c3876tl_closed c3876tr_closed
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 3820853217
noncomputable def c3877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fcf3333fc3330f8f3efccc0cdc03730d3cc003030c033003c70cd
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3877t⟩
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  decide +kernel
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 3822621217
noncomputable def c3878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c3878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d30c340c0d003c4c00d330343031030c7fff0fcfc0fff0000c43c31
noncomputable def c3878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c3878tll c3878tlr
noncomputable def c3878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30323c0c83fcd0cf34f3cd3ff34f0cd0f3343f0d03c34cf0d0c334fccd
noncomputable def c3878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33cf3333c0ccfc333fcccff320c0f8f3323f0c833320fcc83c3e
noncomputable def c3878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c3878trl c3878trr
noncomputable def c3878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c3878tl c3878tr
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3878t⟩
theorem c3878tll_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878tll.values = true := by
  decide +kernel
theorem c3878tlr_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878tlr.values = true := by
  decide +kernel
theorem c3878tl_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c3878tll c3878tlr (by decide +kernel) c3878tll_closed c3878tlr_closed
theorem c3878trl_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878trl.values = true := by
  decide +kernel
theorem c3878trr_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878trr.values = true := by
  decide +kernel
theorem c3878tr_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c3878trl c3878trr (by decide +kernel) c3878trl_closed c3878trr_closed
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c3878tl c3878tr (by decide +kernel) c3878tl_closed c3878tr_closed
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 3820893297
noncomputable def c3879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf333c3cff0ccc3ec0cccf303f70f1c0f4c0c00c0c3003c70fd
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3879t⟩
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879t.values = true := by
  decide +kernel
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 3820893537
noncomputable def c3880tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f0fff0cc0f0c0fc3cfc00ff0000c330300cfc03ff0
noncomputable def c3880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc03ff0cffcf3ff333fc30ff3c3fc0cff0f3fc
noncomputable def c3880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c3880tll c3880tlr
noncomputable def c3880trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f7c0fdf0ff4c03d3fff000f103fc7c03d
noncomputable def c3880trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0c33cf0cf3cf3c3ffe0fff4303e0cff8f033
noncomputable def c3880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c3880trl c3880trr
noncomputable def c3880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c3880tl c3880tr
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xf0fc300), c3880t⟩
theorem c3880tll_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tll.values = true := by
  decide +kernel
theorem c3880tlr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tlr.values = true := by
  decide +kernel
theorem c3880tl_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c3880tll c3880tlr (by decide +kernel) c3880tll_closed c3880tlr_closed
theorem c3880trl_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880trl.values = true := by
  decide +kernel
theorem c3880trr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880trr.values = true := by
  decide +kernel
theorem c3880tr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c3880trl c3880trr (by decide +kernel) c3880trl_closed c3880trr_closed
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c3880tl c3880tr (by decide +kernel) c3880tl_closed c3880tr_closed
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 3820933237
noncomputable def c3881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f7c03d003c403cc03f300ff1000300ff03ffc0f0f0000c030f03cfc000cc
noncomputable def c3881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3c30cf0fff8f0333c33c3ffd0c0f833fd00ff7c3fdf3ff433fe
noncomputable def c3881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c3881tl c3881tr
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3881t⟩
theorem c3881tl_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881tl.values = true := by
  decide +kernel
theorem c3881tr_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881tr.values = true := by
  decide +kernel
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c3881tl c3881tr (by decide +kernel) c3881tl_closed c3881tr_closed
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 3820933257
noncomputable def c3882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd00ff4c03d003c40ff1f00f40ff03ffc0f0f0000c030f03cfc00fcc
noncomputable def c3882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffd0cff40ffd0fff43ffe
noncomputable def c3882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3882tl c3882tr
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3882t⟩
theorem c3882tl_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tl.values = true := by
  decide +kernel
theorem c3882tr_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tr.values = true := by
  decide +kernel
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3882tl c3882tr (by decide +kernel) c3882tl_closed c3882tr_closed
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 3820933277
noncomputable def c3883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc033f0000c030f03c3c0f3f0
noncomputable def c3883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7c0fd00ff7c03d003c40ff1300f4c0fd
noncomputable def c3883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c3883tll c3883tlr
noncomputable def c3883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff8303e00ffbcffd0cff40ffd33ff43ffd
noncomputable def c3883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cf0cf0fff8f0330c33c33cf
noncomputable def c3883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c3883trl c3883trr
noncomputable def c3883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3883tl c3883tr
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3883t⟩
theorem c3883tll_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tll.values = true := by
  decide +kernel
theorem c3883tlr_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tlr.values = true := by
  decide +kernel
theorem c3883tl_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c3883tll c3883tlr (by decide +kernel) c3883tll_closed c3883tlr_closed
theorem c3883trl_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883trl.values = true := by
  decide +kernel
theorem c3883trr_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883trr.values = true := by
  decide +kernel
theorem c3883tr_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c3883trl c3883trr (by decide +kernel) c3883trl_closed c3883trr_closed
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3883tl c3883tr (by decide +kernel) c3883tl_closed c3883tr_closed
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 3820933297
noncomputable def c3884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd003f7c0fd300f400f103fc7c03d3ffc0f3f003fc0f0f0000c030f000fc00fcc
noncomputable def c3884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf00f3c30cf3c33cf3cf0fff8303e0cffbcffd0cff40ffd0fff4f033
noncomputable def c3884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3884tl c3884tr
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3884t⟩
theorem c3884tl_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tl.values = true := by
  decide +kernel
theorem c3884tr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tr.values = true := by
  decide +kernel
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3884tl c3884tr (by decide +kernel) c3884tl_closed c3884tr_closed
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 3820933337
noncomputable def c3885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc0f0f0000c00f300c3c0f3f0
noncomputable def c3885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7c0fd00ff4c03d003c40cf103fc7c03d
noncomputable def c3885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c3885tll c3885tlr
noncomputable def c3885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff8303e0fcfbcffd0cff40ffd33ff43ffd
noncomputable def c3885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3c30cf3c0ccf3f33ffccf0cf
noncomputable def c3885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3885trl c3885trr
noncomputable def c3885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3885tl c3885tr
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3885t⟩
theorem c3885tll_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tll.values = true := by
  decide +kernel
theorem c3885tlr_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tlr.values = true := by
  decide +kernel
theorem c3885tl_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c3885tll c3885tlr (by decide +kernel) c3885tll_closed c3885tlr_closed
theorem c3885trl_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885trl.values = true := by
  decide +kernel
theorem c3885trr_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885trr.values = true := by
  decide +kernel
theorem c3885tr_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3885trl c3885trr (by decide +kernel) c3885trl_closed c3885trr_closed
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3885tl c3885tr (by decide +kernel) c3885tl_closed c3885tr_closed
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 3820933397
noncomputable def c3886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff7c0fdf33f7c03d03fc4c03df3cf40fcc03fc0fff03f3c000300c3c0f0f03cfc000f1
noncomputable def c3886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c30cf00fcc0ff33c33c0f330fff8f0330c0f833fdf3ff43ffd0cff80cf3
noncomputable def c3886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3886tl c3886tr
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3886t⟩
theorem c3886tl_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886tl.values = true := by
  decide +kernel
theorem c3886tr_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886tr.values = true := by
  decide +kernel
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3886tl c3886tr (by decide +kernel) c3886tl_closed c3886tr_closed
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 3820933437
noncomputable def c3887tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff0fc0f3f3f003fc0fff03c3c3f0f0000c3f0300c3c0f3f0
noncomputable def c3887tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc4fffcffff000f1fcff00ffcfc3f033fc3cff03ffc
noncomputable def c3887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c3887tll c3887tlr
noncomputable def c3887trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff433fd3cff7f3fdfc3f403fdf00f7c0fd3c3f7c3fd
noncomputable def c3887trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c30cf3c33cf3cf0cff83ffe3fff7fffd0c0f8f033
noncomputable def c3887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c3887trl c3887trr
noncomputable def c3887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c3887tl c3887tr
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3887t⟩
theorem c3887tll_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tll.values = true := by
  decide +kernel
theorem c3887tlr_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tlr.values = true := by
  decide +kernel
theorem c3887tl_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c3887tll c3887tlr (by decide +kernel) c3887tll_closed c3887tlr_closed
theorem c3887trl_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887trl.values = true := by
  decide +kernel
theorem c3887trr_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887trr.values = true := by
  decide +kernel
theorem c3887tr_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c3887trl c3887trr (by decide +kernel) c3887trl_closed c3887trr_closed
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c3887tl c3887tr (by decide +kernel) c3887tl_closed c3887tr_closed
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 3820933457
noncomputable def c3888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd003c40ff1300f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffdf0ff433fd0fff43ffe
noncomputable def c3888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3888tl c3888tr
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3888t⟩
theorem c3888tl_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888tl.values = true := by
  decide +kernel
theorem c3888tr_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888tr.values = true := by
  decide +kernel
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3888tl c3888tr (by decide +kernel) c3888tl_closed c3888tr_closed
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 3820933477
noncomputable def c3889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd003c40ff1300f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffdf0ff433fd0fff43ffe
noncomputable def c3889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3889tl c3889tr
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3889t⟩
theorem c3889tl_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889tl.values = true := by
  decide +kernel
theorem c3889tr_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889tr.values = true := by
  decide +kernel
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3889tl c3889tr (by decide +kernel) c3889tl_closed c3889tr_closed
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 3820933497
noncomputable def c3890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff4c0fdf03f4c03d003c40ff1f00f4fff003fc03ff00cfc000300c3c0f0f03cfc00ffc
noncomputable def c3890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf0ff3cf0cf3c0cc30cf0cf3c33fe0fff4303e33ff7c3fd0cff40ffdf3ff43ffe
noncomputable def c3890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3890tl c3890tr
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3890t⟩
theorem c3890tl_closed : every (GhostNGram.checkLocal c3890M c3890S 2) c3890tl.values = true := by
  decide +kernel
theorem c3890tr_closed : every (GhostNGram.checkLocal c3890M c3890S 2) c3890tr.values = true := by
  decide +kernel
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 2) c3890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3890tl c3890tr (by decide +kernel) c3890tl_closed c3890tr_closed
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 3820933537
noncomputable def c3891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd003c40ff1300f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffdf0ff433fd0fff43ffe
noncomputable def c3891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3891tl c3891tr
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3891t⟩
theorem c3891tl_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891tl.values = true := by
  decide +kernel
theorem c3891tr_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891tr.values = true := by
  decide +kernel
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3891tl c3891tr (by decide +kernel) c3891tl_closed c3891tr_closed
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 3820933557
noncomputable def c3892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd003c40ff1300f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffdf0ff433fd0fff43ffe
noncomputable def c3892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3892tl c3892tr
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3892t⟩
theorem c3892tl_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tl.values = true := by
  decide +kernel
theorem c3892tr_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tr.values = true := by
  decide +kernel
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3892tl c3892tr (by decide +kernel) c3892tl_closed c3892tr_closed
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 3820933597
noncomputable def c3893tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd00ff4c03d003c40ff1f00f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3893tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf03fcc30cf3c33c33fe0fff83ffd0cff7cffd0c0f8f033
noncomputable def c3893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3893tl c3893tr
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3893t⟩
theorem c3893tl_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893tl.values = true := by
  decide +kernel
theorem c3893tr_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893tr.values = true := by
  decide +kernel
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3893tl c3893tr (by decide +kernel) c3893tl_closed c3893tr_closed
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 8940805237
noncomputable def c3894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c430c3c33f0cc3c0c0c00c303003c3c0c
noncomputable def c3894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3e0fc4ff1ffc4cfe
noncomputable def c3894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3894tl c3894tr
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3894t⟩
theorem c3894tl_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894tl.values = true := by
  decide +kernel
theorem c3894tr_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894tr.values = true := by
  decide +kernel
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3894tl c3894tr (by decide +kernel) c3894tl_closed c3894tr_closed
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 8940805257
noncomputable def c3895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0ccccf03c40300c30c3e
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3895t⟩
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  decide +kernel
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 8940965277
noncomputable def c3896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0308c3ef0cc0f100c000c0c30002
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3896t⟩
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  decide +kernel
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 8941285277
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80fe30f83c200f833e0c080f1000800c00c03300c300c2
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033cc0f3c3cccf3fcccf3f3ccf3330cfc33fccfff3
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 8941445277
noncomputable def c3898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33003c0c200c030c03c4c3e
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3898t⟩
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  decide +kernel
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 8941765277
noncomputable def c3899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f80c20f0830c00c033003c4f3e
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3899t⟩
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  decide +kernel
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 8942085277
noncomputable def c3900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccf3ef0cfcf30f0830203080f100c030c0008c3e
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3900t⟩
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  decide +kernel
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 8942245277
noncomputable def c3901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333fcf3fccc0f30fcfc3330f8f3e03080300c300f10f08333
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3901t⟩
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  decide +kernel
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 8942885277
noncomputable def c3902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30fbc3303c40300c300f2
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3902t⟩
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  decide +kernel
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 8943045277
noncomputable def c3903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8c3303c83f230f80f100c800c00c03300c30332
noncomputable def c3903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333cff3ffcccf33ccff33f3ccc0f
noncomputable def c3903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3903tl c3903tr
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3903t⟩
theorem c3903tl_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tl.values = true := by
  decide +kernel
theorem c3903tr_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tr.values = true := by
  decide +kernel
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3903tl c3903tr (by decide +kernel) c3903tl_closed c3903tr_closed
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 8943525277
noncomputable def c3904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc40f133c7cf10c30f0c00c0c0cf033f0c
noncomputable def c3904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3ec0c80f2c3c8cfe
noncomputable def c3904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3904tl c3904tr
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3904t⟩
theorem c3904tl_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tl.values = true := by
  decide +kernel
theorem c3904tr_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tr.values = true := by
  decide +kernel
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3904tl c3904tr (by decide +kernel) c3904tl_closed c3904tr_closed
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 8943685277
noncomputable def c3905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc3ef0cc0f200c030c03c43f2
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3905t⟩
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905t.values = true := by
  decide +kernel
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 8943845277
noncomputable def c3906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30fbc330fcc0f200c030c03c43f2
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3906t⟩
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  decide +kernel
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 8940805297
noncomputable def c3907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f30fccc3e00c030c03c7c33
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3907t⟩
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907t.values = true := by
  decide +kernel
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 8940805337
noncomputable def c3908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330f8f3e00c030c03c7c33
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3908t⟩
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  decide +kernel
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 8941125357
noncomputable def c3909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c73c313f0c7fc31f0c300c31000c0030c30c303c31
noncomputable def c3909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cfcc0f8f0330c33ff302f03c433023cc08303e
noncomputable def c3909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3909tl c3909tr
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3909t⟩
theorem c3909tl_closed : every (GhostNGram.checkLocal c3909M c3909S 2) c3909tl.values = true := by
  decide +kernel
theorem c3909tr_closed : every (GhostNGram.checkLocal c3909M c3909S 2) c3909tr.values = true := by
  decide +kernel
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 2) c3909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3909tl c3909tr (by decide +kernel) c3909tl_closed c3909tr_closed
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 8941445357
noncomputable def c3910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f0ccf0230f8f3e00c40f100c03300c30c02
noncomputable def c3910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fff3333c3cff3cf3f3fccf0f333ccff3
noncomputable def c3910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c3910tl c3910tr
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3910t⟩
theorem c3910tl_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910tl.values = true := by
  decide +kernel
theorem c3910tr_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910tr.values = true := by
  decide +kernel
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c3910tl c3910tr (by decide +kernel) c3910tl_closed c3910tr_closed
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 8941765357
noncomputable def c3911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccf3ef0cfcf33c080f1300830c00c000c00c4c3e
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3911t⟩
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  decide +kernel
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 8942085357
noncomputable def c3912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3008f0200f803100c03300c300f1
noncomputable def c3912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffcc0cf333ff3330cfc333ccfcf3
noncomputable def c3912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3912tl c3912tr
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3912t⟩
theorem c3912tl_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tl.values = true := by
  decide +kernel
theorem c3912tr_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tr.values = true := by
  decide +kernel
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3912tl c3912tr (by decide +kernel) c3912tl_closed c3912tr_closed
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 8942245357
noncomputable def c3913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf003cccff3cfc33fccfff330f8c023c0803100c030c03c4f3e
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3913t⟩
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  decide +kernel
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 8943045357
noncomputable def c3914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f8c323cc803100c030c03c4f3e
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3914t⟩
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914t.values = true := by
  decide +kernel
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 8943365357
noncomputable def c3915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320cc40f130c83cc00c030c0330031
noncomputable def c3915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc333fc8c3e3cfbf33
noncomputable def c3915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3915tl c3915tr
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3915t⟩
theorem c3915tl_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tl.values = true := by
  decide +kernel
theorem c3915tr_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tr.values = true := by
  decide +kernel
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3915tl c3915tr (by decide +kernel) c3915tl_closed c3915tr_closed
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 8943685357
noncomputable def c3916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30c8f3230f803100c000c0c300f1
noncomputable def c3916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333fff3f0cff33f3ccc0f
noncomputable def c3916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3916tl c3916tr
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3916t⟩
theorem c3916tl_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tl.values = true := by
  decide +kernel
theorem c3916tr_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tr.values = true := by
  decide +kernel
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3916tl c3916tr (by decide +kernel) c3916tl_closed c3916tr_closed
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 8943845357
noncomputable def c3917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333fcf3f0cff33ffccc3e30c8f3200c40300cc030c03c4f3e
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3917t⟩
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917t.values = true := by
  decide +kernel
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 8940965377
noncomputable def c3918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc00230f830c00c033003c4f3e
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3918t⟩
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918t.values = true := by
  decide +kernel
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 8941285377
noncomputable def c3919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80fe30f83c200f833e0c080f1000800c00c03300c300c2
noncomputable def c3919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033cc0f3c3cccf3fcccf3f3ccf3330cfc33fccfff3
noncomputable def c3919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3919tl c3919tr
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3919t⟩
theorem c3919tl_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tl.values = true := by
  decide +kernel
theorem c3919tr_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tr.values = true := by
  decide +kernel
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3919tl c3919tr (by decide +kernel) c3919tl_closed c3919tr_closed
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 8941445377
noncomputable def c3920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333fcf3fccc0f30fcfc333cf803300080300c300f130f8333
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3920t⟩
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  decide +kernel
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 8941765377
noncomputable def c3921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf80f100c030c000bc33
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3921t⟩
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  decide +kernel
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 8942085377
noncomputable def c3922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf80f100c030c000bc33
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3922t⟩
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 1) c3922t.values = true := by
  decide +kernel
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 8942245377
noncomputable def c3923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccff3cff3303cc3f300ccc3e3cf80f100c030c000bc33
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3923t⟩
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  decide +kernel
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 8942885377
noncomputable def c3924tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0cfc33c0c00c0330303030c
noncomputable def c3924tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200fbf3230cbc323ccbcf2
noncomputable def c3924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3924tll c3924tlr
noncomputable def c3924trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccfffe3cfbf3ef3f8c33
noncomputable def c3924trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cfffcfc0ffc3cccf
noncomputable def c3924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3924trl c3924trr
noncomputable def c3924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3924tl c3924tr
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3924t⟩
theorem c3924tll_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tll.values = true := by
  decide +kernel
theorem c3924tlr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tlr.values = true := by
  decide +kernel
theorem c3924tl_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3924tll c3924tlr (by decide +kernel) c3924tll_closed c3924tlr_closed
theorem c3924trl_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924trl.values = true := by
  decide +kernel
theorem c3924trr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924trr.values = true := by
  decide +kernel
theorem c3924tr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3924trl c3924trr (by decide +kernel) c3924trl_closed c3924trr_closed
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3924tl c3924tr (by decide +kernel) c3924tl_closed c3924tr_closed
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 8943045377
noncomputable def c3925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333fcf33ccff33ffccc3330f8f3e03c40300cc030c00cbc33
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3925t⟩
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  decide +kernel
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 8943365377
noncomputable def c3926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e33f803e0fc403230f830c3c300f000c033030300f1
noncomputable def c3926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffc3c0cff33fcf3ffccf3330cfc33fccfc0f
noncomputable def c3926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3926tl c3926tr
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3926t⟩
theorem c3926tl_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tl.values = true := by
  decide +kernel
theorem c3926tr_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tr.values = true := by
  decide +kernel
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3926tl c3926tr (by decide +kernel) c3926tl_closed c3926tr_closed
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 8943525377
noncomputable def c3927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf80f100c030c00cbc33
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3927t⟩
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  decide +kernel
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 8943685377
noncomputable def c3928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f80f20fc80f100c030c00c8f3e
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3928t⟩
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  decide +kernel
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 8943845377
noncomputable def c3929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0ccc3e3cf80f100c030c00cbf33
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3929t⟩
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929t.values = true := by
  decide +kernel
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 8940805397
noncomputable def c3930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0ccf3e00cc0f100c030c30fbf33
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3930t⟩
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930t.values = true := by
  decide +kernel
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 8940805457
noncomputable def c3931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30fbc3ef0cc0f133c4f3c00c033cfcf3cf1
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3931t⟩
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931t.values = true := by
  decide +kernel
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 8940965477
noncomputable def c3932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cf3f3c03c433c00c3030c0f333c
noncomputable def c3932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0fbc33333fcc2f3c4c023308c3e
noncomputable def c3932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3932tl c3932tr
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3932t⟩
theorem c3932tl_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932tl.values = true := by
  decide +kernel
theorem c3932tr_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932tr.values = true := by
  decide +kernel
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3932tl c3932tr (by decide +kernel) c3932tl_closed c3932tr_closed
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 8941765477
noncomputable def c3933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30fbc3303c40300cf0cc2
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3933t⟩
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933t.values = true := by
  decide +kernel
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 8942085477
noncomputable def c3934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3f08c3e0cf80f100c03300cf0cc2
noncomputable def c3934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff3fccccf3f3cfff3
noncomputable def c3934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3934tl c3934tr
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3934t⟩
theorem c3934tl_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tl.values = true := by
  decide +kernel
theorem c3934tr_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tr.values = true := by
  decide +kernel
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3934tl c3934tr (by decide +kernel) c3934tl_closed c3934tr_closed
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 8942245477
noncomputable def c3935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcff33f3cc30f3cf8fc230f80f100c033c330bc33
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3935t⟩
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  decide +kernel
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 8942885477
noncomputable def c3936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30fbc3ef0cc0f133c8f3c00c033cfcf3cf2
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3936t⟩
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  decide +kernel
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 8943045477
noncomputable def c3937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf30f8cf2f3cbc3303c4f3cfcf3c3c00c0c3c0cf3c32
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3937t⟩
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  decide +kernel
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 8943365477
noncomputable def c3938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0cf0f3c00c0c3cf0f3f3c
noncomputable def c3938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3ef0c8cf2f3c8cfe
noncomputable def c3938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3938tl c3938tr
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3938t⟩
theorem c3938tl_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tl.values = true := by
  decide +kernel
theorem c3938tr_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tr.values = true := by
  decide +kernel
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3938tl c3938tr (by decide +kernel) c3938tl_closed c3938tr_closed
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 8943685477
noncomputable def c3939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3fef0cccf200c033c03c4c3e
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3939t⟩
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  decide +kernel
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 8943845477
noncomputable def c3940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cff3cfc33fccfff330f8cf23fc833c00c033003c4f3e
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3940t⟩
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  decide +kernel
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 8940805497
noncomputable def c3941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fcccf3f3cfff3f0ccc3e3cf833c00c033003c7f33
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3941t⟩
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  decide +kernel
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 8940805537
noncomputable def c3942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf80fc03c43f130f033c00c00f00fc0f3c
noncomputable def c3942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33ffbc33fccfc0f
noncomputable def c3942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3942tl c3942tr
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3942t⟩
theorem c3942tl_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tl.values = true := by
  decide +kernel
theorem c3942tr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tr.values = true := by
  decide +kernel
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3942tl c3942tr (by decide +kernel) c3942tl_closed c3942tr_closed
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 8940805557
noncomputable def c3943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330f8f3e00c033c03c7c33
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3943t⟩
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943t.values = true := by
  decide +kernel
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 8940965577
noncomputable def c3944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc0c230f833c00c003c03c4f3e
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3944t⟩
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  decide +kernel
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 8941285577
noncomputable def c3945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc3e0cf8f3e03c40c200c03300cf003e
noncomputable def c3945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cff3ccff33ccff3333cfff3
noncomputable def c3945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3945tl c3945tr
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3945t⟩
theorem c3945tl_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tl.values = true := by
  decide +kernel
theorem c3945tr_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tr.values = true := by
  decide +kernel
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3945tl c3945tr (by decide +kernel) c3945tl_closed c3945tr_closed
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 8941445577
noncomputable def c3946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf003fcf3ffcc30ff0ccc3e3cf80f100c033c030bf33
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3946t⟩
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946t.values = true := by
  decide +kernel
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 8941765577
noncomputable def c3947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc0c230f833c00c033003c4f3e
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3947t⟩
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  decide +kernel
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 8942085577
noncomputable def c3948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f830203080f100c033c0008f3e
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3948t⟩
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  decide +kernel
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 8942245577
noncomputable def c3949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccff3cff3303cc3f3f0ccc3e3cf80f100c033c0308333
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3949t⟩
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  decide +kernel
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 8942565577
noncomputable def c3950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e03c40f230f833c00c003c30f0f3c
noncomputable def c3950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333fff3f0cff33f3ccc0f
noncomputable def c3950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3950tl c3950tr
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3950t⟩
theorem c3950tl_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tl.values = true := by
  decide +kernel
theorem c3950tr_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tr.values = true := by
  decide +kernel
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3950tl c3950tr (by decide +kernel) c3950tl_closed c3950tr_closed
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 8942885577
noncomputable def c3951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf80f100c033c03cbc33
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3951t⟩
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951t.values = true := by
  decide +kernel
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 8943045577
noncomputable def c3952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccfffcff33f3ccc0f3cf80f230f833c00c003c03c7c33
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3952t⟩
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  decide +kernel
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 8943365577
noncomputable def c3953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8c3e0fc40f23cf833c3cf003c00c03f030f00f1
noncomputable def c3953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03fcf3f0cff33ffccf0f
noncomputable def c3953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3953tl c3953tr
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3953t⟩
theorem c3953tl_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tl.values = true := by
  decide +kernel
theorem c3953tr_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tr.values = true := by
  decide +kernel
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3953tl c3953tr (by decide +kernel) c3953tl_closed c3953tr_closed
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 8943525577
noncomputable def c3954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe03c8c3e3cf8f3c03c4c3c00c003c0cf03f1
noncomputable def c3954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03fcf3f0cff33ffccf0f
noncomputable def c3954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3954tl c3954tr
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3954t⟩
theorem c3954tl_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tl.values = true := by
  decide +kernel
theorem c3954tr_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tr.values = true := by
  decide +kernel
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3954tl c3954tr (by decide +kernel) c3954tl_closed c3954tr_closed
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 8943685577
noncomputable def c3955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc3f230f80f100c033c03c8f3e
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3955t⟩
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  decide +kernel
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 8943845577
noncomputable def c3956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f3fccfcf3ffccc3e3cf80f100c033c03cbc33
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3956t⟩
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  decide +kernel
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 8940805597
noncomputable def c3957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f303cfcf3ffccf3ef0cc0f100c033c30fbf33
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3957t⟩
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  decide +kernel
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 10220813217
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13037cf10fc4ff1c3c00f100c303003c0cf1
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3e0c34f0dfc34cfe
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 10220821217
noncomputable def c3959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0ccccf0c3403003c4c3e
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3959t⟩
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  decide +kernel
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 10221789217
noncomputable def c3960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f80c20f080f100c03300c34f3e
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3960t⟩
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  decide +kernel
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 10223389217
noncomputable def c3961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf200cb0323c34c0d0c343cd0fc4ff003c4cf000c00f00fc000d
noncomputable def c3961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc0ff03fccf3ff8cfe0ff8c3e0fcb3f203fbc33
noncomputable def c3961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3961tl c3961tr
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3961t⟩
theorem c3961tl_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tl.values = true := by
  decide +kernel
theorem c3961tr_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tr.values = true := by
  decide +kernel
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3961tl c3961tr (by decide +kernel) c3961tl_closed c3961tr_closed
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 10220837217
noncomputable def c3962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f30fccc3e00c00f10c37c33
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3962t⟩
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  decide +kernel
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 10220853217
noncomputable def c3963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330f8f3e00c00f10c37c33
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3963t⟩
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  decide +kernel
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 10221021217
noncomputable def c3964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c403103c70f000c3030ccc33f0
noncomputable def c3964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d3fc7ff10037c0d
noncomputable def c3964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3964tll c3964tlr
noncomputable def c3964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefff8f3e3c08c3ef0fbf3e
noncomputable def c3964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff3cfff3f03cccf
noncomputable def c3964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3964trl c3964trr
noncomputable def c3964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3964tl c3964tr
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3964t⟩
theorem c3964tll_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tll.values = true := by
  decide +kernel
theorem c3964tlr_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tlr.values = true := by
  decide +kernel
theorem c3964tl_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3964tll c3964tlr (by decide +kernel) c3964tll_closed c3964tlr_closed
theorem c3964trl_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964trl.values = true := by
  decide +kernel
theorem c3964trr_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964trr.values = true := by
  decide +kernel
theorem c3964tr_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3964trl c3964trr (by decide +kernel) c3964trl_closed c3964trr_closed
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3964tl c3964tr (by decide +kernel) c3964tl_closed c3964tr_closed
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
noncomputable def c3965M : Machine 4 := unpackMachine4 10222621217
noncomputable def c3965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c3965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc333cc8c3e3cfbf33
noncomputable def c3965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3965tl c3965tr
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3965t⟩
theorem c3965tl_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tl.values = true := by
  decide +kernel
theorem c3965tr_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tr.values = true := by
  decide +kernel
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3965tl c3965tr (by decide +kernel) c3965tl_closed c3965tr_closed
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 10221029217
noncomputable def c3966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc00230f80f100c03300c34f3e
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3966t⟩
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  decide +kernel
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 10221829217
noncomputable def c3967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf830d00c00f1000bc33
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3967t⟩
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  decide +kernel
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 10222629217
noncomputable def c3968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c430d0334cf000c0c303cc0ff0
noncomputable def c3968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc330cc8c3e3cfbf33
noncomputable def c3968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3968tl c3968tr
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3968t⟩
theorem c3968tl_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tl.values = true := by
  decide +kernel
theorem c3968tr_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tr.values = true := by
  decide +kernel
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3968tl c3968tr (by decide +kernel) c3968tl_closed c3968tr_closed
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 10220877217
noncomputable def c3969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0ccf3e00cc30d00c00f130fbf33
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3969t⟩
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  decide +kernel
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 10220893237
noncomputable def c3970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33333f3fdccf43fd30f80f1c3c700c00c0cf0333033d
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3970t⟩
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970t.values = true := by
  decide +kernel
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 10220893337
noncomputable def c3971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4fcc03c430c00c0cf03fc0ccc
noncomputable def c3971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333ff3330f8f3ef0cfcf3
noncomputable def c3971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3971tl c3971tr
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3971t⟩
theorem c3971tl_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971tl.values = true := by
  decide +kernel
theorem c3971tr_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971tr.values = true := by
  decide +kernel
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3971tl c3971tr (by decide +kernel) c3971tl_closed c3971tr_closed
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 10220893357
noncomputable def c3972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4c3ef0cc0f100c0cf0333033d
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3972t⟩
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  decide +kernel
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 10220893437
noncomputable def c3973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7cfc03c433df3c3c3c00c3c3033c0cfc
noncomputable def c3973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30fbc33333cffd33f7cfd0ff7ffd
noncomputable def c3973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3973tl c3973tr
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3973t⟩
theorem c3973tl_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tl.values = true := by
  decide +kernel
theorem c3973tr_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tr.values = true := by
  decide +kernel
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3973tl c3973tr (by decide +kernel) c3973tl_closed c3973tr_closed
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 10220893477
noncomputable def c3974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40f10cf4cfc00c0cf0f3c3cfc
noncomputable def c3974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cc3e0ff4ffdfff7c3e
noncomputable def c3974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3974tl c3974tr
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3974t⟩
theorem c3974tl_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974tl.values = true := by
  decide +kernel
theorem c3974tr_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974tr.values = true := by
  decide +kernel
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3974tl c3974tr (by decide +kernel) c3974tl_closed c3974tr_closed
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 10220893497
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7cfc03c4c3df3c3c3c00c3c3033c0cfc
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc3ef0cfc0f0ff4ffdfcf4cfdf3f7ffd
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 10220893537
noncomputable def c3976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c3976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cffef0ccccf30f83fd3ff4f3d30f433d33f4cfe
noncomputable def c3976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3976tl c3976tr
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3976t⟩
theorem c3976tl_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tl.values = true := by
  decide +kernel
theorem c3976tr_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tr.values = true := by
  decide +kernel
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3976tl c3976tr (by decide +kernel) c3976tl_closed c3976tr_closed
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 10220893557
noncomputable def c3977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4c3ef0cc0f100c0cf033f033d
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3977t⟩
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977t.values = true := by
  decide +kernel
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 10220893577
noncomputable def c3978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc3e0ffbc3303c433d00c0cf033f03fd
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3978t⟩
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978t.values = true := by
  decide +kernel
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 10220901217
noncomputable def c3979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30fbc3ef0cc33d3cf4cf100c00f1f3c7f3d
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3979t⟩
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  decide +kernel
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 10220933237
noncomputable def c3980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3d30f8c3d03c43f10cf400c0c300f000c03300fc00cc
noncomputable def c3980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc3333f8ffefccfc0f
noncomputable def c3980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3980tl c3980tr
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3980t⟩
theorem c3980tl_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tl.values = true := by
  decide +kernel
theorem c3980tr_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tr.values = true := by
  decide +kernel
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3980tl c3980tr (by decide +kernel) c3980tl_closed c3980tr_closed
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 10220933257
noncomputable def c3981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf8c3d0cf4f3d03c43f100c00f0033003d
noncomputable def c3981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33ffbc33fccfc0f
noncomputable def c3981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3981tl c3981tr
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3981t⟩
theorem c3981tl_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tl.values = true := by
  decide +kernel
theorem c3981tr_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tr.values = true := by
  decide +kernel
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3981tl c3981tr (by decide +kernel) c3981tl_closed c3981tr_closed
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 10220933337
noncomputable def c3982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf8c3d0cf4f3d03300f100c033003c03f1
noncomputable def c3982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33ffbc33fccfc0f
noncomputable def c3982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3982tl c3982tr
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3982t⟩
theorem c3982tl_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tl.values = true := by
  decide +kernel
theorem c3982tr_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tr.values = true := by
  decide +kernel
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3982tl c3982tr (by decide +kernel) c3982tl_closed c3982tr_closed
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 10220933397
noncomputable def c3983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe3cf4c3e3cf83f130f40cc00c00f003c433d
noncomputable def c3983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c3f3ffcc0f30ccff33f3cfc0f
noncomputable def c3983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3983tl c3983tr
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3983t⟩
theorem c3983tl_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983tl.values = true := by
  decide +kernel
theorem c3983tr_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983tr.values = true := by
  decide +kernel
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3983tl c3983tr (by decide +kernel) c3983tl_closed c3983tr_closed
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 10220933437
noncomputable def c3984tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c3984tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c43f130f4ffc33f3cfc0ff3ffc
noncomputable def c3984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3984tll c3984tlr
noncomputable def c3984trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8c3e3cf8cfef3f4ffd3cf7f3d33f7ffd
noncomputable def c3984trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc0ffccfcf3ffcff0f
noncomputable def c3984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3984trl c3984trr
noncomputable def c3984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3984tl c3984tr
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3984t⟩
theorem c3984tll_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tll.values = true := by
  decide +kernel
theorem c3984tlr_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tlr.values = true := by
  decide +kernel
theorem c3984tl_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3984tll c3984tlr (by decide +kernel) c3984tll_closed c3984tlr_closed
theorem c3984trl_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984trl.values = true := by
  decide +kernel
theorem c3984trr_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984trr.values = true := by
  decide +kernel
theorem c3984tr_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3984trl c3984trr (by decide +kernel) c3984trl_closed c3984trr_closed
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3984tl c3984tr (by decide +kernel) c3984tl_closed c3984tr_closed
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 10220933457
noncomputable def c3985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f833d3cf4c3e03c43f100c00f003f0c3d
noncomputable def c3985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c3985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3985tl c3985tr
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3985t⟩
theorem c3985tl_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tl.values = true := by
  decide +kernel
theorem c3985tr_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tr.values = true := by
  decide +kernel
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3985tl c3985tr (by decide +kernel) c3985tl_closed c3985tr_closed
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3986M : Machine 4 := unpackMachine4 10220933477
noncomputable def c3986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f833d3cf4c3e03c43f100c00f003f0c3d
noncomputable def c3986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c3986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3986tl c3986tr
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3986t⟩
theorem c3986tl_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tl.values = true := by
  decide +kernel
theorem c3986tr_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tr.values = true := by
  decide +kernel
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3986tl c3986tr (by decide +kernel) c3986tl_closed c3986tr_closed
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 10220933497
noncomputable def c3987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0cf4f3d30f83f100f40fc00c00f003c4c3d
noncomputable def c3987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03fcf3f0cff33ffccf0f
noncomputable def c3987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3987tl c3987tr
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3987t⟩
theorem c3987tl_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tl.values = true := by
  decide +kernel
theorem c3987tr_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tr.values = true := by
  decide +kernel
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3987tl c3987tr (by decide +kernel) c3987tl_closed c3987tr_closed
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 10220933537
noncomputable def c3988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf8c3d0cf4f3d03f00f100c00f00fc03f1
noncomputable def c3988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33ffbc33fccfc0f
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3988t⟩
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  decide +kernel
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 10220933557
noncomputable def c3989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f833d3cf4c3e03c43f100c00f003f0c3d
noncomputable def c3989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c3989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3989tl c3989tr
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989tl_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989tl.values = true := by
  decide +kernel
theorem c3989tr_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989tr.values = true := by
  decide +kernel
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3989tl c3989tr (by decide +kernel) c3989tl_closed c3989tr_closed
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 10220933597
noncomputable def c3990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f833d3cf4c3e03c43f100c00f003f0c3d
noncomputable def c3990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0fcfff3f0cff33f3cfc0f
noncomputable def c3990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3990tl c3990tr
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3990t⟩
theorem c3990tl_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990tl.values = true := by
  decide +kernel
theorem c3990tr_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990tr.values = true := by
  decide +kernel
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3990tl c3990tr (by decide +kernel) c3990tl_closed c3990tr_closed
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 10220941217
noncomputable def c3991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330f8f3e00c00f10cf7c33
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3991t⟩
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  decide +kernel
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 10221909217
noncomputable def c3992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc0c230f80f100c03300cf4f3e
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3992t⟩
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  decide +kernel
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 10223509217
noncomputable def c3993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8c3e3cf40f23cf803d30f40f100c03f00fc433d
noncomputable def c3993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03fcf3f0cff33ffccf0f
noncomputable def c3993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3993tl c3993tr
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3993t⟩
theorem c3993tl_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993tl.values = true := by
  decide +kernel
theorem c3993tr_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993tr.values = true := by
  decide +kernel
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3993tl c3993tr (by decide +kernel) c3993tl_closed c3993tr_closed
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 10220957217
noncomputable def c3994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f303cfcf3ffccf3ef0cc33d00c00f130fbf33
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3994t⟩
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  decide +kernel
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 11501125217
noncomputable def c3995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccf3e33f8ffe0c08c3e00c00f10fc433e
noncomputable def c3995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fc0ff3ccff3ffccccf
noncomputable def c3995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3995tl c3995tr
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3995t⟩
theorem c3995tl_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tl.values = true := by
  decide +kernel
theorem c3995tr_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tr.values = true := by
  decide +kernel
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3995tl c3995tr (by decide +kernel) c3995tl_closed c3995tr_closed
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 11501765217
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fcccf3f3cfff3f0cc33e3cf830200c00f130fbf33
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 11501973217
noncomputable def c3997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0c08f0230f800d00c003103c4c02
noncomputable def c3997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccccf0f3fcf3f0cff3333ccff3
noncomputable def c3997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3997tl c3997tr
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3997t⟩
theorem c3997tl_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tl.values = true := by
  decide +kernel
theorem c3997tr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tr.values = true := by
  decide +kernel
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3997tl c3997tr (by decide +kernel) c3997tl_closed c3997tr_closed
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 11502053217
noncomputable def c3998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e33f8c3e0c08f020cf83f100f403100c00f003c4c02
noncomputable def c3998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3cff3ffcccf3f0cff33f3cfc0f
noncomputable def c3998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3998tl c3998tr
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3998t⟩
theorem c3998tl_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tl.values = true := by
  decide +kernel
theorem c3998tr_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tr.values = true := by
  decide +kernel
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3998tl c3998tr (by decide +kernel) c3998tl_closed c3998tr_closed
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 11502581217
noncomputable def c3999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdc334ccdc0370f100340cd00c4ff0ffc0cf000c3c30f3c00f1
noncomputable def c3999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf3fcfc3333ccccf0cf8f3230f83323f34c32cccb33e
noncomputable def c3999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3999tl c3999tr
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3999t⟩
theorem c3999tl_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tl.values = true := by
  decide +kernel
theorem c3999tr_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tr.values = true := by
  decide +kernel
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3999tl c3999tr (by decide +kernel) c3999tl_closed c3999tr_closed
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 11502613217
noncomputable def c4000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0f3433230f8ff000c033033c00f1
noncomputable def c4000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccccf0f3fcf3f0cff3333ccff3
noncomputable def c4000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4000tl c4000tr
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4000t⟩
theorem c4000tl_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tl.values = true := by
  decide +kernel
theorem c4000tr_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tr.values = true := by
  decide +kernel
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4000tl c4000tr (by decide +kernel) c4000tl_closed c4000tr_closed
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 11502661217
noncomputable def c4001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c83323ff7cfd0ff7ffdf0f7c3103c4cf000c3c303fc0cfd
noncomputable def c4001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccfffccccf0f3ccf3f3cff3e0cf8f3ef0ccff3
noncomputable def c4001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4001tl c4001tr
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4001t⟩
theorem c4001tl_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tl.values = true := by
  decide +kernel
theorem c4001tr_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tr.values = true := by
  decide +kernel
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4001tl c4001tr (by decide +kernel) c4001tl_closed c4001tr_closed
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 11502693217
noncomputable def c4002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0cc8c3e0cf80f10fc43f000c0cf03fc03fd
noncomputable def c4002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3fcfff3f0cccf3f3cfc0f
noncomputable def c4002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4002tl c4002tr
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4002t⟩
theorem c4002tl_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tl.values = true := by
  decide +kernel
theorem c4002tr_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tr.values = true := by
  decide +kernel
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4002tl c4002tr (by decide +kernel) c4002tl_closed c4002tr_closed
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 11502725217
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3ef3fbc3e0cf8f3e3fc433200c00f133c4c3e
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3fcfff3f0cccf3f3cfc0f
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 11503365217
noncomputable def c4004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0cc33e3cf8cfe0fc433200c00f003c4c3e
noncomputable def c4004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cfffcfc0f33cfcf33fcff0f
noncomputable def c4004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c4004tl c4004tr
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4004t⟩
theorem c4004tl_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tl.values = true := by
  decide +kernel
theorem c4004tr_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tr.values = true := by
  decide +kernel
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c4004tl c4004tr (by decide +kernel) c4004tl_closed c4004tr_closed
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 11503525217
noncomputable def c4005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fcccf3f3cfff3f0cc33e3cf833200c00f130fbf33
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4005t⟩
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  decide +kernel
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 15342245277
noncomputable def c4006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33f0cc0ff03c700200c0c0cf030c3e
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c4006t⟩
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  decide +kernel
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 15343685277
noncomputable def c4007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccf2f3c80f100c3c0cc0c8c3e
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4007t⟩
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  decide +kernel
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 15343845277
noncomputable def c4008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e30cf0f1c0cb03e3333ccc00c0c0cf0300f1
noncomputable def c4008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff33cfcf303ffcff
noncomputable def c4008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4008tl c4008tr
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4008t⟩
theorem c4008tl_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tl.values = true := by
  decide +kernel
theorem c4008tr_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tr.values = true := by
  decide +kernel
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4008tl c4008tr (by decide +kernel) c4008tl_closed c4008tr_closed
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 15340805337
noncomputable def c4009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cfc0c00c000c30300f1
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4009t⟩
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  decide +kernel
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 15340949357
noncomputable def c4010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef0ccc3d33f7c0c00c3c3003c4c3e
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4010t⟩
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  decide +kernel
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 15340949397
noncomputable def c4011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fef0ccc3f03c4cfd00c3c30f030c3e
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4011t⟩
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  decide +kernel
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 15340869437
noncomputable def c4012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8ccdf334c3e33f3cfc00c3c30f0f00f1
noncomputable def c4012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcf3fcfbc3333cccff
noncomputable def c4012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4012tl c4012tr
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4012t⟩
theorem c4012tl_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012tl.values = true := by
  decide +kernel
theorem c4012tr_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012tr.values = true := by
  decide +kernel
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4012tl c4012tr (by decide +kernel) c4012tl_closed c4012tr_closed
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 15340949437
noncomputable def c4013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccfdf3f7c3c00c3c3003c4c3e
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4013t⟩
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  decide +kernel
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 15341445477
noncomputable def c4014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc0230fbcfc00c3c3c33f00f1
noncomputable def c4014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f3cfcff
noncomputable def c4014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4014tl c4014tr
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4014t⟩
theorem c4014tl_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tl.values = true := by
  decide +kernel
theorem c4014tr_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tr.values = true := by
  decide +kernel
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4014tl c4014tr (by decide +kernel) c4014tl_closed c4014tr_closed
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 15340805537
noncomputable def c4015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffc00ff033fc3cff030fc3c3f0f03c000c00ff0fc0f3f0fc
noncomputable def c4015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc303e0cff800f13fff3fffc03fc43ffe
noncomputable def c4015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c4015tl c4015tr
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4015t⟩
theorem c4015tl_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tl.values = true := by
  decide +kernel
theorem c4015tr_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tr.values = true := by
  decide +kernel
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c4015tl c4015tr (by decide +kernel) c4015tl_closed c4015tr_closed
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 15340949557
noncomputable def c4016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c3c3c03c4c3e
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4016t⟩
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  decide +kernel
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 15340869577
noncomputable def c4017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e33f833ef334c3e3cfbcfc03c7c3c00c3c3033f0ccd
noncomputable def c4017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccf3f3cfffe0ff8ffef0cfc3f
noncomputable def c4017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4017tl c4017tr
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4017t⟩
theorem c4017tl_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tl.values = true := by
  decide +kernel
theorem c4017tr_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tr.values = true := by
  decide +kernel
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4017tl c4017tr (by decide +kernel) c4017tl_closed c4017tr_closed
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 15340933577
noncomputable def c4018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f830fe3c3fbf0fd003c4f0fd0c0f8f3fcfc3f033fcfc0f00030fc0c0f03c3c3f3f3fc
noncomputable def c4018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ff0cffcf3ff3c3fff03f0c3fff0ff3c0ccfffeffff80ffe3cffbf3fe0fff8f03f
noncomputable def c4018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c4018tl c4018tr
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4018t⟩
theorem c4018tl_closed : every (GhostNGram.checkLocal c4018M c4018S 2) c4018tl.values = true := by
  decide +kernel
theorem c4018tr_closed : every (GhostNGram.checkLocal c4018M c4018S 2) c4018tr.values = true := by
  decide +kernel
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 2) c4018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c4018tl c4018tr (by decide +kernel) c4018tl_closed c4018tr_closed
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 15340949577
noncomputable def c4019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4019t⟩
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  decide +kernel
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 16620997217
noncomputable def c4020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008c3ef034ccdf3370f133c4c3100c303003c7cf1
noncomputable def c4020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff3cf03fc0cfc3333cccff
noncomputable def c4020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4020tl c4020tr
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4020t⟩
theorem c4020tl_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tl.values = true := by
  decide +kernel
theorem c4020tr_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tr.values = true := by
  decide +kernel
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4020tl c4020tr (by decide +kernel) c4020tl_closed c4020tr_closed
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 16622597217
noncomputable def c4021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf337c3203c70f100c3c3030c7c0d
noncomputable def c4021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0fccfff0cccf3f3cfcff
noncomputable def c4021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4021tl c4021tr
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4021t⟩
theorem c4021tl_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021tl.values = true := by
  decide +kernel
theorem c4021tr_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021tr.values = true := by
  decide +kernel
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4021tl c4021tr (by decide +kernel) c4021tl_closed c4021tr_closed
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 16620853337
noncomputable def c4022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc0f100c000c3033c0d
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4022t⟩
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  decide +kernel
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 16620853357
noncomputable def c4023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc00d00c0c0c03c7c0d
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4023t⟩
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  decide +kernel
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 16620853437
noncomputable def c4024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f03433cffc0c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c4024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcffcd30f83cd3337ccd3f34f3e
noncomputable def c4024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4024tl c4024tr
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4024t⟩
theorem c4024tl_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024tl.values = true := by
  decide +kernel
theorem c4024tr_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024tr.values = true := by
  decide +kernel
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4024tl c4024tr (by decide +kernel) c4024tl_closed c4024tr_closed
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 16620853537
noncomputable def c4025tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0fc3c3ccf0ff3c0c0f0f03c000c003f003fc03c3c
noncomputable def c4025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30dfc034fc0dff0340ff10f3f003fc003c4f00d
noncomputable def c4025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c4025tll c4025tlr
noncomputable def c4025trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff8303e0f0f833feff337f3cd3fc37ff0dfc337ffcd
noncomputable def c4025trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0f3fcfcff3cffc30ff3f0ccf3333fcccf0ff
noncomputable def c4025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c4025trl c4025trr
noncomputable def c4025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c4025tl c4025tr
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4025t⟩
theorem c4025tll_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tll.values = true := by
  decide +kernel
theorem c4025tlr_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tlr.values = true := by
  decide +kernel
theorem c4025tl_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c4025tll c4025tlr (by decide +kernel) c4025tll_closed c4025tlr_closed
theorem c4025trl_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025trl.values = true := by
  decide +kernel
theorem c4025trr_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025trr.values = true := by
  decide +kernel
theorem c4025tr_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c4025trl c4025trr (by decide +kernel) c4025trl_closed c4025trr_closed
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c4025tl c4025tr (by decide +kernel) c4025tl_closed c4025tr_closed
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 16620853557
noncomputable def c4026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffcf333ffc3330f8f3efccc0cdf037f0d3cf00300cc0c3c03c7ccd
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4026t⟩
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  decide +kernel
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 16622621217
noncomputable def c4027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d0034c0d0c37ff000c7f3000c3c30f3c00f1
noncomputable def c4027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffccf3230fbfcdf334fcd30c8f3e
noncomputable def c4027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4027tl c4027tr
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4027t⟩
theorem c4027tl_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tl.values = true := by
  decide +kernel
theorem c4027tr_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tr.values = true := by
  decide +kernel
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4027tl c4027tr (by decide +kernel) c4027tl_closed c4027tr_closed
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 16622637217
noncomputable def c4028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd03c4cf100c3c30f0c7cf1
noncomputable def c4028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33ffc3ff0fbc3330fc33f
noncomputable def c4028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4028tl c4028tr
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4028t⟩
theorem c4028tl_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tl.values = true := by
  decide +kernel
theorem c4028tr_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tr.values = true := by
  decide +kernel
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4028tl c4028tr (by decide +kernel) c4028tl_closed c4028tr_closed
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 16620893297
noncomputable def c4029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c30f033c3d
noncomputable def c4029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f3cfcff
noncomputable def c4029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4029tl c4029tr
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4029t⟩
theorem c4029tl_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029tl.values = true := by
  decide +kernel
theorem c4029tr_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029tr.values = true := by
  decide +kernel
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4029tl c4029tr (by decide +kernel) c4029tl_closed c4029tr_closed
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 16620893537
noncomputable def c4030tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff000f10fff3f3fc03ff0fffc0cff0f0fcfc3f00ff0000c3f030fc0f0f3fc
noncomputable def c4030tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff0c3fc3ffe3c0ccf0ff0c0fbf3fdffff4f0fd3c0f7f03dfc3f433fe
noncomputable def c4030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4030tl c4030tr
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4030t⟩
theorem c4030tl_closed : every (GhostNGram.checkLocal c4030M c4030S 2) c4030tl.values = true := by
  decide +kernel
theorem c4030tr_closed : every (GhostNGram.checkLocal c4030M c4030S 2) c4030tr.values = true := by
  decide +kernel
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 2) c4030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4030tl c4030tr (by decide +kernel) c4030tl_closed c4030tr_closed
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 16620933257
noncomputable def c4031tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c330fff00c330f3f0000c030f03c3c00ff0
noncomputable def c4031tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f7c03d3c0f40ff103f30ffcc003c4c03d
noncomputable def c4031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c4031tll c4031tlr
noncomputable def c4031trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff40ffdf3ff433fdfc3f403fdf0ff7f3fd
noncomputable def c4031trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffcf0330c0f833fe0fff830ff
noncomputable def c4031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c4031trl c4031trr
noncomputable def c4031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c4031tl c4031tr
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4031t⟩
theorem c4031tll_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031tll.values = true := by
  decide +kernel
theorem c4031tlr_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031tlr.values = true := by
  decide +kernel
theorem c4031tl_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c4031tll c4031tlr (by decide +kernel) c4031tll_closed c4031tlr_closed
theorem c4031trl_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031trl.values = true := by
  decide +kernel
theorem c4031trr_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031trr.values = true := by
  decide +kernel
theorem c4031tr_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c4031trl c4031trr (by decide +kernel) c4031trl_closed c4031trr_closed
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c4031tl c4031tr (by decide +kernel) c4031tl_closed c4031tr_closed
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 16620933337
noncomputable def c4032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4fcc00c030c33300f1
noncomputable def c4032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fff3330f8f3ef0cfcf3
noncomputable def c4032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4032tl c4032tr
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4032t⟩
theorem c4032tl_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tl.values = true := by
  decide +kernel
theorem c4032tr_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tr.values = true := by
  decide +kernel
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4032tl c4032tr (by decide +kernel) c4032tl_closed c4032tr_closed
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 16620933397
noncomputable def c4033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffcfccff0cffc3ef0ccf3ff0f4cf1f3c7ccc00c0ccc03c4c3e
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4033t⟩
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033t.values = true := by
  decide +kernel
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 16620933437
noncomputable def c4034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffcfdf0f4cfd30fbffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4034t⟩
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  decide +kernel
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 16620933537
noncomputable def c4035tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff103ff03ffc3fff003fc0cff030fc000c00ff03c3f0f3fc
noncomputable def c4035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc303e0cffbf3fdfc0f7f0fdffff43ffe
noncomputable def c4035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c4035tl c4035tr
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4035t⟩
theorem c4035tl_closed : every (GhostNGram.checkLocal c4035M c4035S 2) c4035tl.values = true := by
  decide +kernel
theorem c4035tr_closed : every (GhostNGram.checkLocal c4035M c4035S 2) c4035tr.values = true := by
  decide +kernel
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 2) c4035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c4035tl c4035tr (by decide +kernel) c4035tl_closed c4035tr_closed
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 16620933557
noncomputable def c4036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f7f0fd003c40ff13c0f4f3fc03ff030fc000c00ff03c3f0fffc
noncomputable def c4036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc303e0cff83ffd0cff7f3fdffff43ffe
noncomputable def c4036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c4036tl c4036tr
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4036t⟩
theorem c4036tl_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036tl.values = true := by
  decide +kernel
theorem c4036tr_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036tr.values = true := by
  decide +kernel
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c4036tl c4036tr (by decide +kernel) c4036tl_closed c4036tr_closed
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 16620933577
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cfc3d00c0cfc03c4c3e
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 16620941217
noncomputable def c4038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff7f3fdfc3f403fd0cff7f03d0c3f40ff1000c000f13c0f4f0fd
noncomputable def c4038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcf0330c3fcf0ff0c0f833fe0fff4fffdffff43ffe
noncomputable def c4038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4038tl c4038tr
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4038t⟩
theorem c4038tl_closed : every (GhostNGram.checkLocal c4038M c4038S 2) c4038tl.values = true := by
  decide +kernel
theorem c4038tr_closed : every (GhostNGram.checkLocal c4038M c4038S 2) c4038tr.values = true := by
  decide +kernel
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 2) c4038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4038tl c4038tr (by decide +kernel) c4038tl_closed c4038tr_closed
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 16622709217
noncomputable def c4039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c4039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c4039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4039tl c4039tr
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4039t⟩
theorem c4039tl_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tl.values = true := by
  decide +kernel
theorem c4039tr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tr.values = true := by
  decide +kernel
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4039tl c4039tr (by decide +kernel) c4039tl_closed c4039tr_closed
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 21740805237
noncomputable def c4040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc3cc00c000c03300f1
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4040t⟩
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  decide +kernel
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 21740829257
noncomputable def c4041tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3303cc30f33c3cc30fc3c3f0000c003f0c0fc003cc
noncomputable def c4041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc4cff1f3fc43ff1c03c40ff13cf33f3cc003c70ff1
noncomputable def c4041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c4041tll c4041tlr
noncomputable def c4041trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccffb003e0c0f833fe30337c0cdfffc400cdc0334003e
noncomputable def c4041trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff0c3ff30ff3c3fc00fffcff830333c0cf00ff
noncomputable def c4041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c4041trl c4041trr
noncomputable def c4041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4041tl c4041tr
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4041t⟩
theorem c4041tll_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041tll.values = true := by
  decide +kernel
theorem c4041tlr_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041tlr.values = true := by
  decide +kernel
theorem c4041tl_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c4041tll c4041tlr (by decide +kernel) c4041tll_closed c4041tlr_closed
theorem c4041trl_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041trl.values = true := by
  decide +kernel
theorem c4041trr_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041trr.values = true := by
  decide +kernel
theorem c4041tr_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c4041trl c4041trr (by decide +kernel) c4041trl_closed c4041trr_closed
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4041tl c4041tr (by decide +kernel) c4041tl_closed c4041tr_closed
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 21740853257
noncomputable def c4042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330f80cd0f343cc00c033003c4f3e
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4042t⟩
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  decide +kernel
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 21740909257
noncomputable def c4043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30fbc3303c40300f300fd
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4043t⟩
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  decide +kernel
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 21740805277
noncomputable def c4044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f30c3cc30333c0cc00f33c3f00033303f0000c003f030fc300cc
noncomputable def c4044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff10ffc40ff1c3fc4cff1fcf3000f10cf3333cc3cf3300f1
noncomputable def c4044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c4044tll c4044tlr
noncomputable def c4044trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33feccffb00fe303fbc0fec00f8303e3ffc7fff1000f800fe
noncomputable def c4044trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ff00ff0c3ff30ff0c0ff303ffcff830333c0cc00ff
noncomputable def c4044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c4044trl c4044trr
noncomputable def c4044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c4044tl c4044tr
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4044t⟩
theorem c4044tll_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tll.values = true := by
  decide +kernel
theorem c4044tlr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tlr.values = true := by
  decide +kernel
theorem c4044tl_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c4044tll c4044tlr (by decide +kernel) c4044tll_closed c4044tlr_closed
theorem c4044trl_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044trl.values = true := by
  decide +kernel
theorem c4044trr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044trr.values = true := by
  decide +kernel
theorem c4044tr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c4044trl c4044trr (by decide +kernel) c4044trl_closed c4044trr_closed
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c4044tl c4044tr (by decide +kernel) c4044tl_closed c4044tr_closed
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
noncomputable def c4045M : Machine 4 := unpackMachine4 21740805337
noncomputable def c4045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf83cc00c033003c7c33
noncomputable def c4045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4045t⟩
theorem c4045t_closed : every (GhostNGram.checkLocal c4045M c4045S 1) c4045t.values = true := by
  decide +kernel
noncomputable def c4045 : VerifiedNonhalting4 := ⟨c4045M,
  GhostNGram.check_neverHalts c4045M c4045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4045t_closed)⟩
noncomputable def c4046M : Machine 4 := unpackMachine4 21741765357
noncomputable def c4046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020cc40f130083cc00c000c0c30031
noncomputable def c4046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3cfff333ffc333f08c3e3cfbf33
noncomputable def c4046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c4046tl c4046tr
noncomputable def c4046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4046t⟩
theorem c4046tl_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046tl.values = true := by
  decide +kernel
theorem c4046tr_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046tr.values = true := by
  decide +kernel
theorem c4046t_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c4046tl c4046tr (by decide +kernel) c4046tl_closed c4046tr_closed
noncomputable def c4046 : VerifiedNonhalting4 := ⟨c4046M,
  GhostNGram.check_neverHalts c4046M c4046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4046t_closed)⟩
noncomputable def c4047M : Machine 4 := unpackMachine4 21743365357
noncomputable def c4047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3fc8c3ef0cc0f100c03cc0cc4cf2
noncomputable def c4047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4047t⟩
theorem c4047t_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047t.values = true := by
  decide +kernel
noncomputable def c4047 : VerifiedNonhalting4 := ⟨c4047M,
  GhostNGram.check_neverHalts c4047M c4047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4047t_closed)⟩
noncomputable def c4048M : Machine 4 := unpackMachine4 21743685357
noncomputable def c4048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3e0ffbc3303c4cf200c03cc0cc4ff2
noncomputable def c4048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4048t⟩
theorem c4048t_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048t.values = true := by
  decide +kernel
noncomputable def c4048 : VerifiedNonhalting4 := ⟨c4048M,
  GhostNGram.check_neverHalts c4048M c4048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4048t_closed)⟩
noncomputable def c4049M : Machine 4 := unpackMachine4 21740965377
noncomputable def c4049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f10fc430233303cc00c00f00fc0fcc
noncomputable def c4049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fc3ff33ccff333f8ffef0cfc3f
noncomputable def c4049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4049tl c4049tr
noncomputable def c4049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4049t⟩
theorem c4049tl_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tl.values = true := by
  decide +kernel
theorem c4049tr_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tr.values = true := by
  decide +kernel
theorem c4049t_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4049tl c4049tr (by decide +kernel) c4049tl_closed c4049tr_closed
noncomputable def c4049 : VerifiedNonhalting4 := ⟨c4049M,
  GhostNGram.check_neverHalts c4049M c4049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4049t_closed)⟩
noncomputable def c4050M : Machine 4 := unpackMachine4 21741125377
noncomputable def c4050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83f10c08c3e0f30fcc00c03f033300f1
noncomputable def c4050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff0ffcff33ffbc3333cfc3f
noncomputable def c4050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4050tl c4050tr
noncomputable def c4050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4050t⟩
theorem c4050tl_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tl.values = true := by
  decide +kernel
theorem c4050tr_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tr.values = true := by
  decide +kernel
theorem c4050t_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4050tl c4050tr (by decide +kernel) c4050tl_closed c4050tr_closed
noncomputable def c4050 : VerifiedNonhalting4 := ⟨c4050M,
  GhostNGram.check_neverHalts c4050M c4050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4050t_closed)⟩
noncomputable def c4051M : Machine 4 := unpackMachine4 21741285377
noncomputable def c4051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe30f833e0f08302030803e03c43cc3f300cc00c03f033303f1
noncomputable def c4051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fccf33fccc330ff8ffef0cfc3f
noncomputable def c4051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4051tl c4051tr
noncomputable def c4051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4051t⟩
theorem c4051tl_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051tl.values = true := by
  decide +kernel
theorem c4051tr_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051tr.values = true := by
  decide +kernel
theorem c4051t_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4051tl c4051tr (by decide +kernel) c4051tl_closed c4051tr_closed
noncomputable def c4051 : VerifiedNonhalting4 := ⟨c4051M,
  GhostNGram.check_neverHalts c4051M c4051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4051t_closed)⟩
noncomputable def c4052M : Machine 4 := unpackMachine4 21741445377
noncomputable def c4052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0cc0f30fcc30200c03cc03c4c3e
noncomputable def c4052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4052t⟩
theorem c4052t_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052t.values = true := by
  decide +kernel
noncomputable def c4052 : VerifiedNonhalting4 := ⟨c4052M,
  GhostNGram.check_neverHalts c4052M c4052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4052t_closed)⟩
noncomputable def c4053M : Machine 4 := unpackMachine4 21741765377
noncomputable def c4053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf80f100c03cc0c0bc33
noncomputable def c4053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4053t⟩
theorem c4053t_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053t.values = true := by
  decide +kernel
noncomputable def c4053 : VerifiedNonhalting4 := ⟨c4053M,
  GhostNGram.check_neverHalts c4053M c4053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4053t_closed)⟩
noncomputable def c4054M : Machine 4 := unpackMachine4 21742085377
noncomputable def c4054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc30230f80f100c03cc0008f3e
noncomputable def c4054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4054t⟩
theorem c4054t_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054t.values = true := by
  decide +kernel
noncomputable def c4054 : VerifiedNonhalting4 := ⟨c4054M,
  GhostNGram.check_neverHalts c4054M c4054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4054t_closed)⟩
noncomputable def c4055M : Machine 4 := unpackMachine4 21742245377
noncomputable def c4055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfff3cff3303cc3f300ccc3e3cf80f100c03cc0c0bc33
noncomputable def c4055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4055t⟩
theorem c4055t_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055t.values = true := by
  decide +kernel
noncomputable def c4055 : VerifiedNonhalting4 := ⟨c4055M,
  GhostNGram.check_neverHalts c4055M c4055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4055t_closed)⟩
noncomputable def c4056M : Machine 4 := unpackMachine4 21742725377
noncomputable def c4056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cf83320fc4ff130f80f13f33fccf3300300fc0ccc0f30cf1
noncomputable def c4056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcfff3cfc3333ccffe33fbcfefff8ff3
noncomputable def c4056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4056tl c4056tr
noncomputable def c4056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4056t⟩
theorem c4056tl_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056tl.values = true := by
  decide +kernel
theorem c4056tr_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056tr.values = true := by
  decide +kernel
theorem c4056t_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4056tl c4056tr (by decide +kernel) c4056tl_closed c4056tr_closed
noncomputable def c4056 : VerifiedNonhalting4 := ⟨c4056M,
  GhostNGram.check_neverHalts c4056M c4056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4056t_closed)⟩
noncomputable def c4057M : Machine 4 := unpackMachine4 21742885377
noncomputable def c4057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cf8ff20cc8cf230f80f13f33fccf3300300fc0ccc0f303f1
noncomputable def c4057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcfff3cfc3333ccffe33fbcfefff8ff3
noncomputable def c4057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4057tl c4057tr
noncomputable def c4057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4057t⟩
theorem c4057tl_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tl.values = true := by
  decide +kernel
theorem c4057tr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tr.values = true := by
  decide +kernel
theorem c4057t_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4057tl c4057tr (by decide +kernel) c4057tl_closed c4057tr_closed
noncomputable def c4057 : VerifiedNonhalting4 := ⟨c4057M,
  GhostNGram.check_neverHalts c4057M c4057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4057t_closed)⟩
noncomputable def c4058M : Machine 4 := unpackMachine4 21743045377
noncomputable def c4058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83f10cc8c3e0f30fcc00c03f033300f1
noncomputable def c4058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff0ffcff33ffbc3333cfc3f
noncomputable def c4058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4058tl c4058tr
noncomputable def c4058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4058t⟩
theorem c4058tl_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058tl.values = true := by
  decide +kernel
theorem c4058tr_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058tr.values = true := by
  decide +kernel
theorem c4058t_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4058tl c4058tr (by decide +kernel) c4058tl_closed c4058tr_closed
noncomputable def c4058 : VerifiedNonhalting4 := ⟨c4058M,
  GhostNGram.check_neverHalts c4058M c4058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4058t_closed)⟩
noncomputable def c4059M : Machine 4 := unpackMachine4 21743365377
noncomputable def c4059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e33f8c3e0fc43320cf83cc3f303f000c00f033300f1
noncomputable def c4059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcff3ffcccf3f0cff33f3cfc3f
noncomputable def c4059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4059tl c4059tr
noncomputable def c4059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4059t⟩
theorem c4059tl_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059tl.values = true := by
  decide +kernel
theorem c4059tr_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059tr.values = true := by
  decide +kernel
theorem c4059t_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4059tl c4059tr (by decide +kernel) c4059tl_closed c4059tr_closed
noncomputable def c4059 : VerifiedNonhalting4 := ⟨c4059M,
  GhostNGram.check_neverHalts c4059M c4059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4059t_closed)⟩
noncomputable def c4060M : Machine 4 := unpackMachine4 21743525377
noncomputable def c4060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf80f100c03cc0ccbc33
noncomputable def c4060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4060t⟩
theorem c4060t_closed : every (GhostNGram.checkLocal c4060M c4060S 1) c4060t.values = true := by
  decide +kernel
noncomputable def c4060 : VerifiedNonhalting4 := ⟨c4060M,
  GhostNGram.check_neverHalts c4060M c4060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4060t_closed)⟩
noncomputable def c4061M : Machine 4 := unpackMachine4 21743685377
noncomputable def c4061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330f80f20fc80f100c03cc0cc8f3e
noncomputable def c4061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4061t⟩
theorem c4061t_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061t.values = true := by
  decide +kernel
noncomputable def c4061 : VerifiedNonhalting4 := ⟨c4061M,
  GhostNGram.check_neverHalts c4061M c4061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4061t_closed)⟩
noncomputable def c4062M : Machine 4 := unpackMachine4 21743845377
noncomputable def c4062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc0f3f3cfff3f0ccc3e3cf80f100c03cc0ccbf33
noncomputable def c4062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4062t⟩
theorem c4062t_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062t.values = true := by
  decide +kernel
noncomputable def c4062 : VerifiedNonhalting4 := ⟨c4062M,
  GhostNGram.check_neverHalts c4062M c4062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4062t_closed)⟩
noncomputable def c4063M : Machine 4 := unpackMachine4 21740805397
noncomputable def c4063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc0f3f3cfff30cccf3ef0cc0f100c03cc30fbf33
noncomputable def c4063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4063t⟩
theorem c4063t_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063t.values = true := by
  decide +kernel
noncomputable def c4063 : VerifiedNonhalting4 := ⟨c4063M,
  GhostNGram.check_neverHalts c4063M c4063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4063t_closed)⟩
noncomputable def c4064M : Machine 4 := unpackMachine4 21740869437
noncomputable def c4064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ef334c3e0fc7ffc03c4ccd0ff0cfcf3f03f000c3c30f0f0ffc
noncomputable def c4064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3fcccf3f3ccffefcf8cfef0cfff3
noncomputable def c4064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4064tl c4064tr
noncomputable def c4064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4064t⟩
theorem c4064tl_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064tl.values = true := by
  decide +kernel
theorem c4064tr_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064tr.values = true := by
  decide +kernel
theorem c4064t_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4064tl c4064tr (by decide +kernel) c4064tl_closed c4064tr_closed
noncomputable def c4064 : VerifiedNonhalting4 := ⟨c4064M,
  GhostNGram.check_neverHalts c4064M c4064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4064t_closed)⟩
noncomputable def c4065M : Machine 4 := unpackMachine4 21740949437
noncomputable def c4065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcffef3f4c3e0ffbffe
noncomputable def c4065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4065tl c4065tr
noncomputable def c4065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4065t⟩
theorem c4065tl_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tl.values = true := by
  decide +kernel
theorem c4065tr_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tr.values = true := by
  decide +kernel
theorem c4065t_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4065tl c4065tr (by decide +kernel) c4065tl_closed c4065tr_closed
noncomputable def c4065 : VerifiedNonhalting4 := ⟨c4065M,
  GhostNGram.check_neverHalts c4065M c4065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4065t_closed)⟩
noncomputable def c4066M : Machine 4 := unpackMachine4 21740829457
noncomputable def c4066t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff0c3ff30330c0f803fe3c0cc30cd03f3403fc000c033f0003c4c03e
noncomputable def c4066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4066t⟩
theorem c4066t_closed : every (GhostNGram.checkLocal c4066M c4066S 2) c4066t.values = true := by
  decide +kernel
noncomputable def c4066 : VerifiedNonhalting4 := ⟨c4066M,
  GhostNGram.check_neverHalts c4066M c4066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4066t_closed)⟩
noncomputable def c4067M : Machine 4 := unpackMachine4 21740853457
noncomputable def c4067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3f3c00c033c3cf03fc
noncomputable def c4067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc3ef3c4ccdf337c3e
noncomputable def c4067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4067tl c4067tr
noncomputable def c4067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4067t⟩
theorem c4067tl_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tl.values = true := by
  decide +kernel
theorem c4067tr_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tr.values = true := by
  decide +kernel
theorem c4067t_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4067tl c4067tr (by decide +kernel) c4067tl_closed c4067tr_closed
noncomputable def c4067 : VerifiedNonhalting4 := ⟨c4067M,
  GhostNGram.check_neverHalts c4067M c4067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4067t_closed)⟩
noncomputable def c4068M : Machine 4 := unpackMachine4 21740869457
noncomputable def c4068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f833e3f34ccdf337fcd0fc4ffc03c4cfc00c03f00ff3c0d
noncomputable def c4068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcf33fcfc3333f8ffe33cfff3
noncomputable def c4068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4068tl c4068tr
noncomputable def c4068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4068t⟩
theorem c4068tl_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tl.values = true := by
  decide +kernel
theorem c4068tr_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tr.values = true := by
  decide +kernel
theorem c4068t_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4068tl c4068tr (by decide +kernel) c4068tl_closed c4068tr_closed
noncomputable def c4068 : VerifiedNonhalting4 := ⟨c4068M,
  GhostNGram.check_neverHalts c4068M c4068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4068t_closed)⟩
noncomputable def c4069M : Machine 4 := unpackMachine4 21740909457
noncomputable def c4069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3ef0cc0f133f4ffc00c03fcfff3cfd
noncomputable def c4069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4069t⟩
theorem c4069t_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069t.values = true := by
  decide +kernel
noncomputable def c4069 : VerifiedNonhalting4 := ⟨c4069M,
  GhostNGram.check_neverHalts c4069M c4069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4069t_closed)⟩
noncomputable def c4070M : Machine 4 := unpackMachine4 21740949457
noncomputable def c4070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c03fc03c4c3e
noncomputable def c4070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4070t⟩
theorem c4070t_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070t.values = true := by
  decide +kernel
noncomputable def c4070 : VerifiedNonhalting4 := ⟨c4070M,
  GhostNGram.check_neverHalts c4070M c4070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4070t_closed)⟩
noncomputable def c4071M : Machine 4 := unpackMachine4 21740805477
noncomputable def c4071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3fbc3e33fbc3303c4ffcfff3cfc00c0cfc0ff0c3e
noncomputable def c4071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4071t⟩
theorem c4071t_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071t.values = true := by
  decide +kernel
noncomputable def c4071 : VerifiedNonhalting4 := ⟨c4071M,
  GhostNGram.check_neverHalts c4071M c4071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4071t_closed)⟩
noncomputable def c4072M : Machine 4 := unpackMachine4 21740805497
noncomputable def c4072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccff03c40300ff0c3e
noncomputable def c4072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4072t⟩
theorem c4072t_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072t.values = true := by
  decide +kernel
noncomputable def c4072 : VerifiedNonhalting4 := ⟨c4072M,
  GhostNGram.check_neverHalts c4072M c4072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4072t_closed)⟩
noncomputable def c4073M : Machine 4 := unpackMachine4 21740805537
noncomputable def c4073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcfff0cccfe3ffbc3f0fc4ffc03c4cfc00c03f00ff0c3e
noncomputable def c4073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4073t⟩
theorem c4073t_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073t.values = true := by
  decide +kernel
noncomputable def c4073 : VerifiedNonhalting4 := ⟨c4073M,
  GhostNGram.check_neverHalts c4073M c4073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4073t_closed)⟩
noncomputable def c4074M : Machine 4 := unpackMachine4 21740965577
noncomputable def c4074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc0f100c00fc0ff03c2
noncomputable def c4074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4074t⟩
theorem c4074t_closed : every (GhostNGram.checkLocal c4074M c4074S 1) c4074t.values = true := by
  decide +kernel
noncomputable def c4074 : VerifiedNonhalting4 := ⟨c4074M,
  GhostNGram.check_neverHalts c4074M c4074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4074t_closed)⟩
noncomputable def c4075M : Machine 4 := unpackMachine4 21741285577
noncomputable def c4075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbc3330fc3c230f83fc00c00fc03c40fe
noncomputable def c4075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4075t⟩
theorem c4075t_closed : every (GhostNGram.checkLocal c4075M c4075S 1) c4075t.values = true := by
  decide +kernel
noncomputable def c4075 : VerifiedNonhalting4 := ⟨c4075M,
  GhostNGram.check_neverHalts c4075M c4075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4075t_closed)⟩
noncomputable def c4076M : Machine 4 := unpackMachine4 21741445577
noncomputable def c4076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f10f08c3e0ff0ffc00c03f033f00f1
noncomputable def c4076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbc33f0fccff
noncomputable def c4076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4076tl c4076tr
noncomputable def c4076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4076t⟩
theorem c4076tl_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tl.values = true := by
  decide +kernel
theorem c4076tr_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tr.values = true := by
  decide +kernel
theorem c4076t_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4076tl c4076tr (by decide +kernel) c4076tl_closed c4076tr_closed
noncomputable def c4076 : VerifiedNonhalting4 := ⟨c4076M,
  GhostNGram.check_neverHalts c4076M c4076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4076t_closed)⟩
noncomputable def c4077M : Machine 4 := unpackMachine4 21741765577
noncomputable def c4077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc3c230f83fc00c033003c4f3e
noncomputable def c4077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4077t⟩
theorem c4077t_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077t.values = true := by
  decide +kernel
noncomputable def c4077 : VerifiedNonhalting4 := ⟨c4077M,
  GhostNGram.check_neverHalts c4077M c4077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4077t_closed)⟩
noncomputable def c4078M : Machine 4 := unpackMachine4 21742085577
noncomputable def c4078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330f83020f080f100c03fc0008f3e
noncomputable def c4078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4078t⟩
theorem c4078t_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078t.values = true := by
  decide +kernel
noncomputable def c4078 : VerifiedNonhalting4 := ⟨c4078M,
  GhostNGram.check_neverHalts c4078M c4078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4078t_closed)⟩
noncomputable def c4079M : Machine 4 := unpackMachine4 21742245577
noncomputable def c4079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfff3cff3303cc3f3f0ccc3e3cf80f100c03fc0f08333
noncomputable def c4079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4079t⟩
theorem c4079t_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079t.values = true := by
  decide +kernel
noncomputable def c4079 : VerifiedNonhalting4 := ⟨c4079M,
  GhostNGram.check_neverHalts c4079M c4079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4079t_closed)⟩
noncomputable def c4080M : Machine 4 := unpackMachine4 21742565577
noncomputable def c4080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3e0ffbc333ff00f100c0cfc0ff03f2
noncomputable def c4080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4080t⟩
theorem c4080t_closed : every (GhostNGram.checkLocal c4080M c4080S 1) c4080t.values = true := by
  decide +kernel
noncomputable def c4080 : VerifiedNonhalting4 := ⟨c4080M,
  GhostNGram.check_neverHalts c4080M c4080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4080t_closed)⟩
noncomputable def c4081M : Machine 4 := unpackMachine4 21742885577
noncomputable def c4081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f3ffbc3333fccfe0fc8c3e3ff003033f03fc03c43fe
noncomputable def c4081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4081t⟩
theorem c4081t_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081t.values = true := by
  decide +kernel
noncomputable def c4081 : VerifiedNonhalting4 := ⟨c4081M,
  GhostNGram.check_neverHalts c4081M c4081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4081t_closed)⟩
noncomputable def c4082M : Machine 4 := unpackMachine4 21743045577
noncomputable def c4082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fc3f200c03fc03c4c3e
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4082t⟩
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 1) c4082t.values = true := by
  decide +kernel
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 21743365577
noncomputable def c4083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10fc83fc00c03f033f0ffc
noncomputable def c4083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c4083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4083tl c4083tr
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4083t⟩
theorem c4083tl_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083tl.values = true := by
  decide +kernel
theorem c4083tr_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083tr.values = true := by
  decide +kernel
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4083tl c4083tr (by decide +kernel) c4083tl_closed c4083tr_closed
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 21743525577
noncomputable def c4084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f10fc8ffc00c0cfc0ff00f1
noncomputable def c4084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c4084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4084tl c4084tr
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4084t⟩
theorem c4084tl_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084tl.values = true := by
  decide +kernel
theorem c4084tr_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084tr.values = true := by
  decide +kernel
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4084tl c4084tr (by decide +kernel) c4084tl_closed c4084tr_closed
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 21743685577
noncomputable def c4085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30fbc3303c40300ff03f2
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4085t⟩
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  decide +kernel
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 21743845577
noncomputable def c4086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc3f200c03fc03c4c3e
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4086t⟩
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086t.values = true := by
  decide +kernel
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 21740805597
noncomputable def c4087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0cc3f303c40300ff0c3e
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  decide +kernel
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 23020813257
noncomputable def c4088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc00d00c00cc03c43cd
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4088t⟩
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088t.values = true := by
  decide +kernel
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 23020813457
noncomputable def c4089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c4089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc3ecf34fcdff37c3e
noncomputable def c4089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4089tl c4089tr
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4089t⟩
theorem c4089tl_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tl.values = true := by
  decide +kernel
theorem c4089tr_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tr.values = true := by
  decide +kernel
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4089tl c4089tr (by decide +kernel) c4089tl_closed c4089tr_closed
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 23020813477
noncomputable def c4090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30fbc3303c403003f03cd
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4090t⟩
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  decide +kernel
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 23020981217
noncomputable def c4091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc337cf100340cd03c70f100c303000c4cf1
noncomputable def c4091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3333fcc02cf34fcdff34c3e
noncomputable def c4091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4091tl c4091tr
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4091t⟩
theorem c4091tl_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tl.values = true := by
  decide +kernel
theorem c4091tr_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tr.values = true := by
  decide +kernel
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4091tl c4091tr (by decide +kernel) c4091tl_closed c4091tr_closed
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 23022581217
noncomputable def c4092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30fbc33cf34ccd0f34c32c0370f1003403100c3c3003c40cd
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4092t⟩
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  decide +kernel
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 23020853217
noncomputable def c4093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf80f100c03300f37c33
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4093t⟩
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093t.values = true := by
  decide +kernel
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 23021829217
noncomputable def c4094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf83cd00c00f10c0bc33
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4094t⟩
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  decide +kernel
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 23023429217
noncomputable def c4095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff833e0cc8c3e3cf8ccd0f340f100c00f00fc4fcd
noncomputable def c4095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3fccccf33fcff3f
noncomputable def c4095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4095tl c4095tr
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4095t⟩
theorem c4095tl_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tl.values = true := by
  decide +kernel
theorem c4095tr_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tr.values = true := by
  decide +kernel
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4095tl c4095tr (by decide +kernel) c4095tl_closed c4095tr_closed
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 23020893477
noncomputable def c4096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3ef0cc3fd3ff7cfc00c0cfc03c7ffd
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4096t⟩
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  decide +kernel
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 23021061217
noncomputable def c4097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c4097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc3e3ff7ffdf00bc3e
noncomputable def c4097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4097tl c4097tr
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4097t⟩
theorem c4097tl_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tl.values = true := by
  decide +kernel
theorem c4097tr_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tr.values = true := by
  decide +kernel
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4097tl c4097tr (by decide +kernel) c4097tl_closed c4097tr_closed
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 23022661217
noncomputable def c4098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfff0c8ffdfff4c3ef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4098t⟩
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  decide +kernel
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 23021909217
noncomputable def c4099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc3c230f80f100c03300ff4f3e
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4099t⟩
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  decide +kernel
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 23023509217
noncomputable def c4100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0ff4ffd0fc83f100c03f003c4cfd
noncomputable def c4100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c4100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4100tl c4100tr
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4100t⟩
theorem c4100tl_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tl.values = true := by
  decide +kernel
theorem c4100tr_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tr.values = true := by
  decide +kernel
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4100tl c4100tr (by decide +kernel) c4100tl_closed c4100tr_closed
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 24300805217
noncomputable def c4101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccff30f803003c43fe
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  decide +kernel
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
