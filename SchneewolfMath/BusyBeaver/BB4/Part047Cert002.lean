import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def c207M : Machine 4 := unpackMachine4 1134860467
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc433f1000c73031003c430cc3c330f0000000030000c033f0cc
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fb3033f03f4c032300fb303d003f4003d3cfc7f3f10c0f4c0fd
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 69580467
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f33c0c0330cccf00000c00030003000c0c
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31ff30031c0c40f1
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0ce0f3b3ce003b00efff4032c0c80ce
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 72780467
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c0000030003000c0c
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3100c703130c40f1
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c03b0cecf3bffd0ff73fd3ff7032
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 75980467
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf000c0c00030003003c0c
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f1c0c4c31f0c4cf1
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdf0f40fd00f703d30f70fd
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0ce0f3b3ce003b00efff4032c0c80ce
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 79180467
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cccc03030cccc330f00000000c0000c000300c
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1c03c4c0f1f03c73031000c700310c0c400f1
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dfcfc4003dc00f733f130fc7c3f10cfc4f3f1
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330033003bc00ec000fc0fd003f700fd303f4c032
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 85580467
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x92f004510c24bc511443092f146510824bc511442092f744510824bdd19442092f004510824bc000042092f600010800028000408000000004024b3000010092f600010224bd8114420
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x51912810000c8c4a040000002281015e0446570057d11195c00000444a040578114648015f4451920002b28c944000a0022510002a28c944000b4646510002d194648
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2524452570160) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c96ca223b405900005a22c9600223b4b25a288de12c96ca23784b25a2888ed000a88ddf240595111bad000a8a322f4b258002d990000ca32254000519189501640446eb4b258008de1
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb25a28cc532c96ca3314cb25a288c532c960000c0cb258008c532c96ca2314caf93288a4601648a32918af90008a46016544516c805951945b22be48a22918059328ca46
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23891887538) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34965) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa329445008a5191a2220445946228c65108a200040000), (unpackWindows 5 3 5 0xb2015e592c0028000), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2524452570160) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23891887538) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34965) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 88780467
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56becfb48015b6b3ed20ad68008b48000afb3e0f0002dacf83c015a8b3ed20002800883c000b67be0f00028000408000000004020b3000010082f20001020002a2cf83c
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x167bde540003ecf7950000f7bca0400059ef28100000021e54056810f85400000008a04056bed6b48015b67dad20056a2d6b48015b6b5ad20000010f281
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23220808520) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bed26c1000b6b49b04002d9f26c1000b6b59ed405681126c1000a8b49b04002d9f67b5000a8b59ed4002a2cf7b52c16000b264058010faad015a0459ed4002bed67b5
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1616b5a4f8b058000303016167da4f805822d693e0160fb5a4f80583ecf93e01616b3e4f8ad8000893e2c160021f9405800005a201608b3e4f8058011693e
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706696897) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95221653) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb5acfb5916b59f6022d6b3df67a2cfb3de043c0040000), (unpackWindows 5 3 5 0xb0015a582c0028000), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23220808520) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706696897) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95221653) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 91980467
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30031cf30cccf330fccf03300c3030c000003000f0030cc
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d30f7ff1cfc4ff100f4cf1f3c40f130c7c31c3c43f1
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33230c8032c0cbc323ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0ccc3300fc03f30f0ce0f3b00efcc800e033b3ce
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 95180467
noncomputable def c215tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15c0023140002a111944000b1446510002a23194492f600010200028008944000000004024b30000100000a00010200028111944
noncomputable def c215tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15c84471400572228c502b5c88a31400570111c502b5c84231400574508c50015c0423140ad70108c50015c8423140ad74508c50
noncomputable def c215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744908426320) c215tlll c215tllr
noncomputable def c215tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1771421180add810846001768421180adda10846001760021180add8008460015a0446570056a11195c015b144657005d8108460
noncomputable def c215tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x222540000111281000088c4a0400046312810176844518005dc511460017688a1180adda228460017604451800000002281
noncomputable def c215tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 746725606496) c215tlrl c215tlrr
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23426309200) c215tll c215tlr
noncomputable def c215trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb14636e40568118db9000a84636e4056a118db901640446eb4002a1118b50001144625400022318952c96000b6640028118db9
noncomputable def c215trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa88a23b4056a1088ed000b14223b4056c5088ed000a04223b405681088ed000a88e36e4002a2376c92c9600223b4002a1088ed
noncomputable def c215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23292120505) c215trll c215trlr
noncomputable def c215trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b6488a29180594508a462b6514229180592228a462b6404229180592108a4601640022918ad90008a4601640422918ad92108a46
noncomputable def c215trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa88d1d2c056a11474b000b1451d2c056c51474b000a0451d2c056811474b016484469180594511a462c960000c0c002a11474b
noncomputable def c215trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23891876422) c215trrl c215trrr
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23890757026) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34674837) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1118c511422204451144508421004200040000), (unpackWindows 5 3 5 0xb2015a592c0028000), c215t⟩
theorem c215tlll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlll.values = true := by
  decide +kernel
theorem c215tllr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tllr.values = true := by
  decide +kernel
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744908426320) c215tlll c215tllr (by decide +kernel) c215tlll_closed c215tllr_closed
theorem c215tlrl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlrl.values = true := by
  decide +kernel
theorem c215tlrr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlrr.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 746725606496) c215tlrl c215tlrr (by decide +kernel) c215tlrl_closed c215tlrr_closed
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23426309200) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trll.values = true := by
  decide +kernel
theorem c215trlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trlr.values = true := by
  decide +kernel
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23292120505) c215trll c215trlr (by decide +kernel) c215trll_closed c215trlr_closed
theorem c215trrl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trrl.values = true := by
  decide +kernel
theorem c215trrr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trrr.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23891876422) c215trrl c215trrr (by decide +kernel) c215trrl_closed c215trrr_closed
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23890757026) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34674837) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 101580467
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c0000030003000c0c
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3100c703130c40f1
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0fb0fecffbffd0ff73fd3ff7032
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 104780467
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c0000030003000c0c
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3100c703130c40f1
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0fb0fecffbffd0ff73fd3ff7032
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 107980467
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f330fccff30c0cf030c000003000f000ccc
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff133c7cf1f0c40f1c3c43f1
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3fe3ffbffec3f8cfec0f8c3ef0fbcfe
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 111180467
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100fc43031fc3300031cc0c4300c0c330300000000c0003c000f0cc
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03ecc00cc032303f7c0fd300f8303dcc0f7f3f1ccfc4f3f1000f400fd
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 120780467
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c0000030003000c0c
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3100c703130c40f1
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0fb0fecffbffd0ff73fd3ff7032
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 127180467
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333cc33300ccc333ccc303000cc030c000003000f003c0c
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc7c3103c7031ff3003130c70f1
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c803efff73fd3ff4032f3f70fd33f7c3dc0f4c3d03f43fd
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0cc03030c3fe03fb0fecffb0c3
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 130380467
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c0300f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 450380467
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c0300f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 517580467
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c00ec03b03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 520780467
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c00ec03b03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 533580467
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33003000f4c0323003800310000030000c03000f1
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 536780467
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33003300c8c00e0c0f403f1000f400fd0c0c430cc000c4f0000000030000c03000f1
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 543180467
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003cc00cc00e300c8000e0000c00f1000f4300c000003000000c40032
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 549580467
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03ec0fb03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 552780467
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f1c0c4c3103c4cf1
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7c3d00f703d30f40fd
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0fecff803e3ff7ffdc0cb03e
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 568780467
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03ec0fb03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 575180467
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c3cc3cc00cc03e00cf830c3300c800f1000f4300c000003000000c40332
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1858380467
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003f03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 3138380467
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003f03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 8258380467
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f000f4c032cc00c00310000030000c03000f1
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 14658380467
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300ff03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 22338380467
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300ff03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 709580467
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300cc3333ccc0030c0c0000c00f003c0c
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f1ff30031c0c4cf1
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdf0f40fd00f703d30f70fd
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0ce0f3b3ce003b00efff4032c0c80ce
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 712780467
noncomputable def c239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1c0c40f1c3c7cf1
noncomputable def c239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c239tll c239tlr
noncomputable def c239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d00f703d30f40fd
noncomputable def c239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0cecf3b032cff4ffdfff700e
noncomputable def c239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c239trl c239trr
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tll_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tll.values = true := by
  decide +kernel
theorem c239tlr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tlr.values = true := by
  decide +kernel
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c239tll c239tlr (by decide +kernel) c239tll_closed c239tlr_closed
theorem c239trl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trl.values = true := by
  decide +kernel
theorem c239trr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trr.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c239trl c239trr (by decide +kernel) c239trl_closed c239trr_closed
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 715980467
noncomputable def c240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dcfc4ff1ffc7cf103c70f133c43f1
noncomputable def c240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c240tll c240tlr
noncomputable def c240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd30f7c3d03f4cfd
noncomputable def c240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e00cb03200380ce
noncomputable def c240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c240trl c240trr
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240tll_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tll.values = true := by
  decide +kernel
theorem c240tlr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tlr.values = true := by
  decide +kernel
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c240tll c240tlr (by decide +kernel) c240tll_closed c240tlr_closed
theorem c240trl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240trl.values = true := by
  decide +kernel
theorem c240trr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240trr.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c240trl c240trr (by decide +kernel) c240trl_closed c240trr_closed
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 719180467
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330300c0000030003c003300c
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc403f1c0fc4c0f1c00c400f1c03c7c0f1
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7003d0c0f7f3f10cfc733f13cfc4003d
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cfc00ec00ccc032c03f4c0fdf03f4c00e
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 725580467
noncomputable def c242tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa8a325100028008944000a2a325124bcd11443092f201510c24bc811443092f346510c24bcd11442092f201510824bc811442092f20001020000000010092ce0000400002800040892f200010824bcd194420
noncomputable def c242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2c96000b674000328c89500014646254000323128100000444a04000519128100000022254057d11b95c015e016e570057811b95c015f4451920002d191944015e01519200578114648000b46519200000002281
noncomputable def c242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724093252) c242tll c242tlr
noncomputable def c242trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1642a3291805951145b2016546516c805900545b22c96ca2379405900005a2016404516c8b258a88de5000a8dddf24b258008de5000a8a322f4059011bbad0165446eeb40028a8c8bd000a2dddf24b25a288de5
noncomputable def c242trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb25b28ccd32c962a3334cb25a28ccd32c968a2334cb258008cd32c962a2334cb25b288cd32c960000e0caf92288a6e2be4ca229b8af90008a6e0164ca32918af90002a6e2be42a229b8b258002cd3
noncomputable def c242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23926983238) c242trl c242trr
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23891131309) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x511b0236016e8ca5114022801528c8b28c45182a319442288151000200010000), (unpackWindows 5 3 5 0xb2015e592c0028000), c242t⟩
theorem c242tll_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tll.values = true := by
  decide +kernel
theorem c242tlr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tlr.values = true := by
  decide +kernel
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724093252) c242tll c242tlr (by decide +kernel) c242tll_closed c242tlr_closed
theorem c242trl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242trl.values = true := by
  decide +kernel
theorem c242trr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242trr.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23926983238) c242trl c242trr (by decide +kernel) c242trl_closed c242trr_closed
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23891131309) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 728780467
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15afb3ed20056dacfb48000b6b3e0f0ad68002b48015a2b3ed20002d9ef83c000a2b3e0f00028000408000000004020b38000100000a00220f0002becf83c
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x167bde540003ecf7950000f7bca0400059ef28100000021e54056805985400000008a04056bed6b48015b67dad200568ad6b48015b6b5ad20000010f281
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23220022088) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa2b49b04002bed26c1000b6b59ed405680526c1000b67c9b04002d9f67b5000a2b59ed40028acf7b52c16000b2740580059aad015a0159ed4002bed67b5
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b60000a598b05800038301602b5a4f80583ed693e01616b5a4f80585acf93e0160015a4f80580acf93e000a2cd5b0405800005a20160fb3e4f805859f693e
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766322369) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95221653) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x59b5acfb5856b59f600ad6b3df678acfb3de00200010000), (unpackWindows 5 3 5 0xb0015a582c0028000), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23220022088) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766322369) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95221653) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 731980467
noncomputable def c244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4ff1ffc403df3c43f103c70f133c73f1
noncomputable def c244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c244tll c244tlr
noncomputable def c244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccc33f0cfcf3c03b0cef0c8f32fccb3ce
noncomputable def c244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c244trl c244trr
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tll_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tll.values = true := by
  decide +kernel
theorem c244tlr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tlr.values = true := by
  decide +kernel
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c244tll c244tlr (by decide +kernel) c244tll_closed c244tlr_closed
theorem c244trl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244trl.values = true := by
  decide +kernel
theorem c244trr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244trr.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c244trl c244trr (by decide +kernel) c244trl_closed c244trr_closed
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 735180467
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15e2c63140057e318c50000bbc6e510ad78002c50015e0163140002e371944000a2c6e5100028000408000000004024b38000100000a0022510002e31b944
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x18dc6254000631b8950001b8c4a04000637128100000022254056805b95c00000008a04057e31bc50015f8de31400578b1bc50015fbc6f1400000111281
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23604595792) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1642c6e918059631ba46000b8de36f40028b776c9016400016880028b18dbd000b8c636f40028b1b8b52c96000b674059005bbad015a01636f4002ef18dbd
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbc51f2c002e3747cb015a0151f2c0028b147cb000b8c51f2c0596f18a6e01658de29b80590b18a6e2b64000a9b80590058a6e01658c629b8b258000383
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24007260742) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116504725) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f1bc6362c6c02de378de318c6058c0058c6e200200010000), (unpackWindows 5 3 5 0xb2015a592c0028000), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23604595792) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24007260742) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116504725) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 741580467
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1c0c40f1c3c7cf1
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d00f703d30f40fd
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0fecffb032cff4ffdfff703e
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 744780467
noncomputable def c247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c247tll c247tlr
noncomputable def c247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0fecffb032cff4ffdfff703e
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tll.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tlr.values = true := by
  decide +kernel
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247trl.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247trr.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 747980467
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ff100f703d0fc73f1c3c4cf1f3c4ff1
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c3333fbcfe30fbc3ec3fb3fe
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 751180467
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc733f1000c400f100fc430cc3c330f0000000030000c033f0cc
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03ecc0cfc0fd300c8c03ecc0f400fdfcfc4003d0c0f4c0fd
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 760780467
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1c0c40f1c3c7cf1
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d00f703d30f40fd
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0fecffb032cff4ffdfff703e
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 767180467
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dcfc4ff1ffc7cf103c70f133c43f1
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd30f7c3d03f4cfd
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fec0cb03ec3f8c33
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 773580467
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f300cc3333ccc0030c0c0000c00f003c0c
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c7031f0c4cf1
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdf0f40fd00f703d30f70fd
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0ce0f3b3ce003b00efff4032c0c80ce
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 776780467
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c7c3103c4cf1
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0cecf3b032cff4ffdfff700e
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 779980467
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf1f0c40f1c3c7cf1
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdc0f4c3df0f4cfd
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e00cb03200380ce
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 789580467
noncomputable def c255tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x15109760e5000545c5d83940015109360e500001583935130000560e60e5000545c4d8394000053983944c00015360e51300005000008080000000000800d1c500000200000140008513000055d83944c
noncomputable def c255tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x54424e151b001517138546c35f2ce7177180d7cb4dc5dc6035f2d77177180d7cb4dc4dc6035f2d77137180d7cb0024dc6035f2d360e7180d7cb5d839c6035f2ce7137180d7cb0025dc60
noncomputable def c255tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 237267843259488) c255tlll c255tllr
noncomputable def c255tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1543400938475435f60e7132d0000000084c540000398393150000183934c54000060e4c50100000e4d3140400000000850100545c5e151b14347000005010000002131405434700009315
noncomputable def c255tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x50d7c25d82ce5435f71760b3950d7d83982ce5435f09360b3950d7dc4d82ce4015471385b350055025e16cd5435f7177132d50d7dc4dc4cb5435f0977132d0055024e16cd4015471785b35
noncomputable def c255tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355550432269101) c255tlrl c255tlrr
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1447562859628) c255tll c255tlr
noncomputable def c255trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x50d7d839c5d75435f0937175d00015385b454400055e16d15150d7c00025d75435f7137174d50d7c25dc5d35435f60e7174d00015760e4d15435f0000974d50d7c24dc5d35435f7177174d
noncomputable def c255trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x551839834e8015409360d3a15435371785f4550d5dc5e17d0055000003488550d5dc4e17d15434009785f4550d39c4e17d50d7c25dc5d75435f7177175d15435371385f4550d39c5e17d
noncomputable def c255trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355552177100637) c255trll c255trlr
noncomputable def c255trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x15150e717621854544dc5d886151513713621854545dc4d886151500097621801545d83984e151500093621801543983984e0055025d834e8015471760d3a00551360e6138545439c4d886
noncomputable def c255trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1543537177d8c550d5dc5df631543577137d8c550d0025df6315434e7177d8c550d0024df6315434e7137d8c550d4d839f631543400001c0c550d39839f6315435760e7d8c550d4dc4df63
noncomputable def c255trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 92721327233158) c255trrl c255trrr
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1462188248378) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22775305029) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 29 3 6 0x1c5e109785c4e109385c5dc09771c4dc09371839c7176025d87136024d860e6177174dc5ce7170025d77134dc4ce71360e4c00935d839360e398380008000080000), (unpackWindows 7 3 6 0x1435f005500151154354347000140000), c255t⟩
theorem c255tlll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlll.values = true := by
  decide +kernel
theorem c255tllr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tllr.values = true := by
  decide +kernel
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 237267843259488) c255tlll c255tllr (by decide +kernel) c255tlll_closed c255tllr_closed
theorem c255tlrl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlrl.values = true := by
  decide +kernel
theorem c255tlrr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlrr.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355550432269101) c255tlrl c255tlrr (by decide +kernel) c255tlrl_closed c255tlrr_closed
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1447562859628) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trll.values = true := by
  decide +kernel
theorem c255trlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trlr.values = true := by
  decide +kernel
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355552177100637) c255trll c255trlr (by decide +kernel) c255trll_closed c255trlr_closed
theorem c255trrl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trrl.values = true := by
  decide +kernel
theorem c255trrr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trrr.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 92721327233158) c255trrl c255trrr (by decide +kernel) c255trrl_closed c255trrr_closed
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1462188248378) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22775305029) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part047
