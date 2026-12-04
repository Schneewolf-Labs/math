import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c621M : Machine 4 := unpackMachine4 2607501427
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc40031f00c403f1cc0f000fc00000f0000c0f3c0fc
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c30fefc3f8f00ff03f430320c0f7303d003f73032
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 3887501427
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf43f3d000c403f10c0f4ffc00c0f0f0c000000f0003cf0000fc
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3cff0f0c3f83cfe3c03fccf2f0fc83032033f7c032f03cbcff2
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 7727501427
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef03cc3d03f4c3203f00310003c0030f03f1
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 9007501427
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef03cc3d03f4c3203f00310003c0030f03f1
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 14127501427
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7ffc00c43f1f0f00fc0003c0030f3cfc
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccfe3ffbc3f3ff7ffd33f7cfd0ff4c32
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 15407501427
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d00c7c310fc40fc33f0c3c0003c00f0f3cfc
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33f8ffef0ffffd30c83fd33f7cfd3ff7c32
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 16687501427
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26ad28100019ab4a040000002281015e001ef11f178007bc4000024a4a04005800099c2bee0002671f798000100000000004000b980001000000001d6522fb800099c
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57a535cc57c5e94d7314af8e6b9abd8be29ae6af4002e6b9abd8be39ae6af62f88929abd000a9ae6af40028929abd00015cd5a5400000494ad2be224a6af4af8a6b9abd
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39016085) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22f880497a6000a94d5ed800280497a62be20000e2a2f8800038a2be20125e9805780494dd7c5e0125374afb80024cd7c5f5cd731400580024cd8bee0009334002800038a
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15f9ae635df17e6b98d77c5e24a635c057a6b98d77c5e9ae635c05780028a77c5e000a29caf8d7357e62be294d5f9a2f8a5357e68be35cd5f9805789298d7
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762533814) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23579548869) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcd729ae6b9aa535125201240010000), (unpackWindows 9 3 5 0x45f72bef17c4af8be2f015e002c0028000), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39016085) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762533814) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23579548869) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 20527501427
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d3ff3ffc00c40fc33f0c3c0003c00f0f3cfc
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33f8ffef0fcffdfff7cfd03f4cfd0ff4c32
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 21807501427
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43f130f40fc0003c0030f0031
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfe0ff4ffd30c8ffe
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 23087501427
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0fcc3d03f4c3203f00310003c0030f03f1
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 10303501427
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f00c00003c00fc03cc0
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c43fc03f0cfcf3f0ffc
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff7f3d30f7c3d3cf40fd
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff8cf230c83323cc8ff2
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 23103501427
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc43f1fff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff3fc8cf20fc8cfefff43fd3ff4cfdf0f40fdf3f4c32
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 2575509427
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f4c3203380fc0003c0030f0031
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 3855509427
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c7ffc00c73fcf3f03fc3ff30fcf0f00fcc300000f0000c030f0cfc
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff33800fc33bcf20338cce30cbc3d00cbf31ccc4f3130f4cf2
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 15375509427
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33803ff0c80ce30f7c3d30cb0ce
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 16655509427
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f4c3203380fc0003c0030f0031
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 415509427
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33830330c8c3d3cf4f3203f0c3c3cf3f000003c00f300031
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 479509427
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33830330c8c3d3cf4f3203f0c3c3cf3f000003c00f300031
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 607509427
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303033800330c8c3d3cf4f3203f0c3c3cf3f000003c00f300031
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1247509427
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cc00003c00fc03fc0
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccf3230f4f3d30c80ce
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 2607509427
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f8c0f30f4c3203fb0fc00c4c3c0003c0003f3031
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 3887509427
noncomputable def c642tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fc0ff00c3c3303cc00003c00fc003c0
noncomputable def c642tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313ff3ffc00c7cfcfcf00fc33f03fc
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c642tll c642tlr
noncomputable def c642trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb3323cc80f2fcf7032f0f433d3cf4c32
noncomputable def c642trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3ccfecfc8ff203fbcfe
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tll.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tlr.values = true := by
  decide +kernel
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642trl.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642trr.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 15407509427
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3133f3cfc00c7c3c0003c0030f00fc
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef0f4c32f0c8cfe
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 16687509427
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f3c3c0003c0030f00fc
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef0f4c32f0c8cfe
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 127509427
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f4c3203f80fc0003c0030f0031
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 255509427
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f4c3203f80fc0003c0030f0031
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 447509427
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf3203f8f3d00c4c3d30c8f3cff00c3cfc00000f000300f3000fc
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 639509427
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cc00003c00fc03fc0
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cf3230f4f3d30c80fe
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 831509427
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f33ff4c3203f803130f4c3c0003c0003f0cfd
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 1279509427
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330f4c3203f80fc0003c0030f0031
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 3138717427
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf00fc00c7cc00003c00fc00c3c
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c303030cf320cf4f3d30c8003
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 3845917427
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3200380fc0003c0030f0031
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 3849117427
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3200380fc0003c0030f0031
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 3852317427
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c7ffc00c73fcf3f03fc3ff30fcf0f00fcc300000f0000c030f0cfc
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfc03bcf200380cf30cbc3d00cbf31ccc4f3130f4cf2
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 3861917427
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3200380fc0003c0030f0031
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 3865117427
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3200380fc0003c0030f0031
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 3868317427
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4cfcf3f03fc30f3c3c0003c0003000fc
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00e033cccff0c8cf2f0f403230c800e
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 3881117427
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0c803e30f7c3d30cb03e
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 3884317427
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3200f80fc0003c0030f0031
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 3900317427
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00fb03e033ccf2f3c8c3230f7c3d03c8ff2
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 5314717427
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c7ffc00c73fcf3f03fc3ff30fcf0f00fcc300000f0000c030f0cfc
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333f00f000c00f033ccf200c8c3230f73313cc7f31f0f7cf2
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 5634717427
noncomputable def c662tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f00cc00f303fcc00030030c000000f000fc003f0c0
noncomputable def c662tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d000c403310c0f43cfc3ccf000fc0c3f003fc
noncomputable def c662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c662tll c662tlr
noncomputable def c662trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cc830f20f3c830323ccf40032300c80332
noncomputable def c662trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf30c3c00cf0c33c000fc030c0cc3c330cc00f
noncomputable def c662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c662trl c662trr
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c662t⟩
theorem c662tll_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tll.values = true := by
  decide +kernel
theorem c662tlr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tlr.values = true := by
  decide +kernel
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c662tll c662tlr (by decide +kernel) c662tll_closed c662tlr_closed
theorem c662trl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662trl.values = true := by
  decide +kernel
theorem c662trr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662trr.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c662trl c662trr (by decide +kernel) c662trl_closed c662trr_closed
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 5954717427
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3200cc00f03f00310003c0030f0c3d
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 6274717427
noncomputable def c664tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f3ff3c003f0303c3ff03ffc0fc0f00fc03cf03f3c000f0000003c003f0000cf003fc0
noncomputable def c664tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf7f03d03cf4303d000c40f313c0f4fffc03ff03ffc3cff0fcfcff3f033fcfcff3fffc
noncomputable def c664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c664tll c664tlr
noncomputable def c664trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcc0cf300fcc0033f3fc83ff2c00cc0ff200fc833f2303cbff3d0c0c800f2f03c8cff2
noncomputable def c664trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccf0f33cfccffc33c30cf3c33c0ccff3c3c0f0f33c3cc00fc3fcc000ff003c00cf
noncomputable def c664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c664trl c664trr
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcf0fc300), c664t⟩
theorem c664tll_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tll.values = true := by
  decide +kernel
theorem c664tlr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tlr.values = true := by
  decide +kernel
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c664tll c664tlr (by decide +kernel) c664tll_closed c664tlr_closed
theorem c664trl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664trl.values = true := by
  decide +kernel
theorem c664trr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664trr.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c664trl c664trr (by decide +kernel) c664trl_closed c664trr_closed
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 7682717427
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc80cf3cf403130f4c323cf3cc030f03000003c00fc000fc
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 9474717427
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc00c40fc3cf3f3c33f3cc030f3f000003c000303c3c
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0c33cc8cf2033ff3d30c833d30f7c3d3cf4332
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 10114717427
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cff00c3cf300000f003f000f00f3c
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3fc8cf20fc80f330c8f3dfcf7c3d0cc4c3d0cf4f32
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 10245917427
noncomputable def c668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc030f00c00003c00fc030c0
noncomputable def c668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff3cfcfcf00fc33f03fc
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c668tll c668tlr
noncomputable def c668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbf3d30cbc3d3cc7f3130f4f3d
noncomputable def c668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0e33cbcf20c3bf0e
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tll.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tlr.values = true := by
  decide +kernel
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trl.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trr.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 10249117427
noncomputable def c669tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ee26c2e7000040eb99400010cae6513498000b9c0000d81c40000036191000000000040013b8000100a4ee0000400000000b994
noncomputable def c669tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x277b804dd400026d866eb1d3b804dd40a4ee01375000098000baca268001e69289a36199a47768d866690009b607bac
noncomputable def c669tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84802210716) c669tlll c669tllr
noncomputable def c669tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b49e9b0be404ee26c2f900e9e9b0be44d27a6c2f9134989b0be4a4eedd3750277bb74dd4003a626c2f93b4989b0be4
noncomputable def c669tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b4980026dd001cdd37b0400980026dd4d260009b740004322281001cd8667d0000000228100010388a0689a0000489
noncomputable def c669tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84802210788) c669tlrl c669tlrr
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008894725440) c669tll c669tlr
noncomputable def c669trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1dda004d4e9ed27a6e9b7413be9ba6dda26801353a40e9e9ba6dd4d2626e9b77b4989ba6dd04ee26e9b75349e9ba6dd
noncomputable def c669trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x134489baa36000ad8656293448002a36ed12000a8d8002800058a7768dd353a53448000382000026c0e08002b60758a
noncomputable def c669trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2790176117993) c669trll c669trlr
noncomputable def c669trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee89b0cd20001a6c1d3934489b0cd2ed1226c33480eee9baa3603ba26ea8d9344e9baa36ed13a6ea8d800069b0cba
noncomputable def c669trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9b74d85f001cdd3613e89a374d84f7768dd3613e89a004d84fed13a6c33480eee9b0cd20000013613ddda004d84f
noncomputable def c669trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324168711378) c669trrl c669trrr
noncomputable def c669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4072847157814) c669trl c669trr
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62689879773) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x34dd09ba6c33a6c04d8374d009ad81c0010000), (unpackWindows 12 3 5 0x3ba09dddda5134ed269a4c0e98013001dda253448000), c669t⟩
theorem c669tlll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlll.values = true := by
  decide +kernel
theorem c669tllr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tllr.values = true := by
  decide +kernel
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84802210716) c669tlll c669tllr (by decide +kernel) c669tlll_closed c669tllr_closed
theorem c669tlrl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlrl.values = true := by
  decide +kernel
theorem c669tlrr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlrr.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84802210788) c669tlrl c669tlrr (by decide +kernel) c669tlrl_closed c669tlrr_closed
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008894725440) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669trll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trll.values = true := by
  decide +kernel
theorem c669trlr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trlr.values = true := by
  decide +kernel
theorem c669trl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2790176117993) c669trll c669trlr (by decide +kernel) c669trll_closed c669trlr_closed
theorem c669trrl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trrl.values = true := by
  decide +kernel
theorem c669trrr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trrr.values = true := by
  decide +kernel
theorem c669trr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324168711378) c669trrl c669trrr (by decide +kernel) c669trrl_closed c669trrr_closed
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4072847157814) c669trl c669trr (by decide +kernel) c669trl_closed c669trr_closed
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62689879773) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 10261917427
noncomputable def c670tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c0ff000f300fcc000c0000000f000fc000fc00
noncomputable def c670tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0f33c003f03c3cff300303c3c0f0fc3c
noncomputable def c670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c670tll c670tlr
noncomputable def c670trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf43c3d3f0f4303d00ff0003100cc4f03d
noncomputable def c670trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c00cf0c33c3cf20f0c803320c3c8030e
noncomputable def c670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c670trl c670trr
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c670t⟩
theorem c670tll_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tll.values = true := by
  decide +kernel
theorem c670tlr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tlr.values = true := by
  decide +kernel
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c670tll c670tlr (by decide +kernel) c670tll_closed c670tlr_closed
theorem c670trl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trl.values = true := by
  decide +kernel
theorem c670trr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trr.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c670trl c670trr (by decide +kernel) c670trl_closed c670trr_closed
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 10265117427
noncomputable def c671tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3000cc03f300f0c000000f000fc003f0c0
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff00cfc0f3f000fc3c0f0333c3ccf030fc
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c671tll c671tlr
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c30cf0333c030e0c3c83cf20033c03323ccf430323c0f40c3100cc4303d0ccf43332
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c671t⟩
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tll.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 10268317427
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f433130f43fc03f0cfc00c4f3c30f3c3c0300000f003f00f303f3c
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3bc0e0c3bf0e0038f3233c8c32fcf40320cc8c0e
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 10281117427
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf00c00003c00fc03cc0
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4ffc33f3cfc0ff3ffc
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320cc8f3df3c4c3df0f7f3d
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffcf80cf333c33e33cbcf2f0f8f3e
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 10284317427
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4ffcfff3cfc03f0cfc0ff0f3c30f3c3c0300000f003f00f303f3c
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3cfbcf20cfbf3e3cc8c320cc8f3d30f7c3dfcf4cf2
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 10293917427
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff003133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcf833e3cf80cf3cc8c320cc8f3d30f7c3dfcf4cf2
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 10300317427
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3fc030f3c3c0303cc00003c00fc003c0
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40310cc4c3d0ff0ffc03f0cfcf3f3ffc
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf83f23fc833e3cc80f2fcf4c320cc8cf2
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff80cf333c3fe03f8cfef3f8ffe
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 11714717427
noncomputable def c677tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3fc030f3c3c0303cc00003c00fc003c0
noncomputable def c677tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40310cc4c3d0ff0ffc03f0cfcf3f3ffc
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c677tll c677tlr
noncomputable def c677trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf20fc8ff20cc8f32fcf403230c80f2
noncomputable def c677trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333c30f003cc0ff03cf0f
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tll.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tlr.values = true := by
  decide +kernel
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677trl.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677trr.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 12034717427
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f433130f43fc03f0cfc00c4f3c30f3c3c0300000f003f00f303f3c
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f000c3033ccbf3d00c8c3233c8c0f
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 12354717427
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d0ff00fc33f00313cf0c3cf0f3f000003c00f303f3c
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c333003ccf230c8f3200cfc0f
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 12674717427
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfff00310cc43fc03f0cfcf3f0ffc
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c680tll c680tlr
noncomputable def c680trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333c8ff200ccf323cf7f3d30c80f2
noncomputable def c680trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680trl.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680trr.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 14082717427
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3d30c80fc0003c0030f0031
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 15362717427
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3d30c80fc0003c0030f0031
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 16645917427
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4cfcf3f003130f3c3c0003000f0000fc
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0380ff33ffc3230f7c3d30c8c0e
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 16649117427
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff30f4c32303b0fc00c4c3c0003c0003f3031
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 16668317427
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4cfc0ff003130f3c3c0003c0003000fc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0e03fccff33c800ef0f403230c8c0e
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 16671517427
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc32303803f03f00310003c0030f0c3d
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 16677917427
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230f80fc0003c0030f0031
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 16681117427
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3133f3cfc00c7c3c0003c0030f00fc
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef0f4c32f0cbc3e
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 16684317427
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f3c3c0003c0030f00fc
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef0f4c32f0cbc3e
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 16693917427
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230f80fc0003c0030f0031
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 16700317427
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d0cc4c3dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff80ff33fbc3e03f8ff233c83f230fbcfe
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 16703517427
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230f80fc0003c0030f0031
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 18754717427
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc00c7c3c0003c0030f00fc
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30cbc32f0cfc3f
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 19010717427
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40fc0003c0030f0031
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 20482717427
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcff203fccfff0f4c3200c433130f4cf2
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 21791517427
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40fc00c40f1f300c3c0003c00fc00f3c
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333803f0cfcc0e3cf4c323cc8f0e
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 21804317427
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2eef28100019bbca0400000022810176001eb1371d8007ac4000024aca04006800099c2eea00026737598000100000000004000d980001000000001da523ba800099c
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800038a2ee20000e28bb8e6f9bed8ee2bbe6fb4002e6f9bed8ee39be6fb63b8892bbed000abbe6fb4002892bbed2eea00093363ba80024cd2ee224aefb4bb8aef9bed
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744839885) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5de6f98dedc779be637805daef98de017624ae37b71d892b8dedc76bbe637a3b88049dae000a95df6f80028049dae0176000a29b71d80028a62ee201276b8002df37dbe
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x176012575f71d80495d7dc7695df31c05ddf37cc7dc777cdf31c0005f37797000001256de3b8df37de68ee295df798bb8df37de6000095dde5c05da577cc7
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805479874022) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454708028298) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf2bbe6f9ba577125601240010000), (unpackWindows 9 3 5 0x6e3b01771dd4bbac7712ee200340028000), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744839885) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805479874022) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454708028298) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 21807517427
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f40fc0003c0030f0031
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f30c8cfe3ff80ff
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 21820317427
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x335da1afab4dd760022ad2f9ca1afab4be72000aad00088000bac0023d99eeb335d8008ab4046edecee70000000b894000133ae25000076671000000000040011b8000100ce6a0001022bba8000420
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x13388a0400009af281bdf2d7b73d237bbdbdcccbdf201373d00000002281aeead7b76f2bba810ddbcce6ad7b76f375dbdafab4be72f6bead335dbdafab4ce6a04376f237b89bdccc
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804705258164) c699tll c699tlr
noncomputable def c699trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8deef6bdb9400037b33820022f6bdb7775dbdaf6d500220009b7637ba1af6e5be72f6bdb5735da1af6d5dd7686bdb5775d80086d5be720021b5735d80086d5be7286bdb5735dbdaf6d5
noncomputable def c699trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce6ad7b5fbebbab5ed7efce6a0435fbef7c810d7e7bdf2d7b5f9ebba810d7ef0000d7b5f1c002b5edebe00000135f1c0003dbd996000bd99d62800009bd996000a0137af811bb5ed7df
noncomputable def c699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c699trl c699trr
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64680577) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7b7a26f5bd9bdaf435ed7b4086804d0011d99c0010000), (unpackWindows 10 3 5 0x375de6bbbe737be637b8237aeeb9cd40088000), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804705258164) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699trl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trl.values = true := by
  decide +kernel
theorem c699trr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trr.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c699trl c699trr (by decide +kernel) c699trl_closed c699trr_closed
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64680577) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 21823517427
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30c8cfe3ff80310fc4c3c0003c0003f0c3d
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 23045917427
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33db8000420002a00032b015c89f3c9c057287cf2721db8000420cf6e0001020000000ba940000000040015c80001000000f99c4000004ceba94
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad8010feccae60043fb3339e8008bbcab72013fb32b9c804fecc6c3a0022ef330e8008bbc002af9edad1b9e8002bbcce7a000aef1b9e8008bbc
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2884009132) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339e80087dd002a0009f95b0e80087ddcc3a0021f75b9e80087dd055a87cf3b00000002281ae72043fb3000abe7b6e4055a27cf3b00004ce2281
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2adc810f9f7ae72043e7dc000004f9d7ab60043e7deb98010f9f7057287cf708156a1f3866000a0001628002be6758a055a87cf70815ca1f3866
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10433410) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2945409154764) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x43e627cc087804f0010f99c0010000), (unpackWindows 12 3 5 0xce7adcf730eb61dae720ae6adc8015ae6156c01568000), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2884009132) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10433410) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2945409154764) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 23052317427
noncomputable def c702tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4d964008d7d1193930002d92c6597c000254d003930002d92c39364000064b000133511d92c38e4c000b64b004d908d4591c00000000b4c5000004472d31400000d4470800000000000200013640000080136590000020065f540000202000130000192c
noncomputable def c702tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x38e00b69d813936400023594000e00b69d810004c000235940000447085016597c0008355404d900008d654d93802cb4dd0e38e00b2d37464e3802cb4dd0000e00b2d37438e80000b696193a00002da5800e3802cb4dd0000000008501
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3985729837656) c702tll c702tlr
noncomputable def c702trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x23513939938e002360464d938020d8118038e0023604664e80000858d8000e0023604638e38008d811803a00000963600014d4472c28e81600000b220001400002c29938e00b69d814d93802da7604000008d447023a05800002c28e3a000009636
noncomputable def c702trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x136590083517f38e4c008d459d9393002351670004c008d459d939d0002cb6a00000008d453c03930023516700e74000b2da804d920d44e663936483513999938e08d44e4e00e3823513938e38e08d44e4e4d93823513938e39d0002cb6a
noncomputable def c702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 60277673550) c702trl c702trr
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199036829057) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x8d44020d00234000b00020d447000080000), (unpackWindows 17 3 6 0x193a038e8003a06597d36593936404d964e4ce39300e4c00134d939938e38e38038e000380000), c702t⟩
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tll.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlr.values = true := by
  decide +kernel
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3985729837656) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702trl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trl.values = true := by
  decide +kernel
theorem c702trr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trr.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 60277673550) c702trl c702trr (by decide +kernel) c702trl_closed c702trr_closed
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199036829057) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 23055517427
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c3dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff33fc0ffc3ffcff3f3bff20f383f230c8cf23fcbfce
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 23061917427
noncomputable def c704tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33db8000420cf6e27cd08015c89f3c9c057287cf27015ce9f3c9ccf6e0001020000000ba940000000040015c80001000000f99c4000004ceba94
noncomputable def c704tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55ba7cf50339ebe7abbc055a27cf500156a1f3d40ce7a000aef339e8008bbccf6fa7cd08000a8000cac002af99f2b339ebe68bbc
noncomputable def c704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3563650495520) c704tll c704tlr
noncomputable def c704trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabe7a7b5ce7a0021f773dbe9f346800000008a040004ce2281002af9c1b933db89f3468ae72043fb32b9ccd0feccae733d3fb333dba1f3468
noncomputable def c704trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae73343e7dc000004f9d700013d3e75eb9c810f9f7000a0001628002be6758a002a0009f9400009f33820001a7cce0815ca1f3866
noncomputable def c704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3547305773021) c704trl c704trr
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996947975884) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3e7ad3e687cc4f9cf4f9a1e043c027be680010f99c0010000), (unpackWindows 5 3 5 0x673dae720ae400a8000), c704t⟩
theorem c704tll_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tll.values = true := by
  decide +kernel
theorem c704tlr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tlr.values = true := by
  decide +kernel
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3563650495520) c704tll c704tlr (by decide +kernel) c704tll_closed c704tlr_closed
theorem c704trl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trl.values = true := by
  decide +kernel
theorem c704trr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704trr.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3547305773021) c704trl c704trr (by decide +kernel) c704trl_closed c704trr_closed
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996947975884) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 23065117427
noncomputable def c705tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2fba89b1420beea86c508013be1b1b9c04ee86c6e7013bb9b1b9cbeea0001080000000b994000113ae65000036271000000000040013b8000100beea000102013b89b1b9c
noncomputable def c705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbeeae6c70e2fbae1b1c38bdf6d8e2ad2fba89b1c38beea86c70e2f7d8008ab4bdf6d8a2ad0009b627bacbeeb86c50800098000bacbdf6000aad2f7db62eab4
noncomputable def c705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3279939114016) c705tll c705tlr
noncomputable def c705trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f7db6286d5bdf6d8e1b5400044e2281beeb86c51800000002281bdf60021b56fba89b1460beea86c518277bc5cddc49dee043771277bc50ddc49def1c37712fbab9b1460
noncomputable def c705trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9def14363be77bc70d8ef0000013633c00045cd8cf9dee04363bc002b62758a04ee86c5d7800039b13820026d8b9b7400009b1382000a000162813be1b175e
noncomputable def c705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2550146781) c705trl c705trr
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2713211690436) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x6c7186c5cd8a1b11362d8ba386c5cd8a1a0434026b6280010d89c0010000), (unpackWindows 5 3 5 0x5efb9dee09dc0098000), c705t⟩
theorem c705tll_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tll.values = true := by
  decide +kernel
theorem c705tlr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tlr.values = true := by
  decide +kernel
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3279939114016) c705tll c705tlr (by decide +kernel) c705tll_closed c705tlr_closed
theorem c705trl_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trl.values = true := by
  decide +kernel
theorem c705trr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705trr.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 2) c705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2550146781) c705trl c705trr (by decide +kernel) c705trl_closed c705trr_closed
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2713211690436) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
