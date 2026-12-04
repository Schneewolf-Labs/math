import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2364M : Machine 4 := unpackMachine4 3870788677
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c80332fc33730f13c334f032c03c7f031003c4303c000c3f0303c0f030f1
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03ffc0f0f03ccc0ff303f3c0f0303cf30efcc38330e30ccbc332ccc3b0c0f
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 7710788677
noncomputable def c2365tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2365tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff3ff3cfc3f3fcfc3f0f3fc3c3c0f3f03c0f0f3f33c
noncomputable def c2365tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2365tlll c2365tllr
noncomputable def c2365tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c4ff31ffcc400f1ff0c4f3313c0c7f0313f0c7f331
noncomputable def c2365tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff334f0cdfc334fccdff037f30dfcfc7fff1fc037ff0d
noncomputable def c2365tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2365tlrl c2365tlrr
noncomputable def c2365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2365tll c2365tlr
noncomputable def c2365trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc83c323f0cbfc320c0c8f032fcf34ffcdfff37f032
noncomputable def c2365trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff038f00efc038fc0eff3cbf3f23fccbff32fc3cbfff2
noncomputable def c2365trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2365trll c2365trlr
noncomputable def c2365trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ffccefcf3bffce3fc3bff0e3cc3bf30e0fc3bf0ce
noncomputable def c2365trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0f3cc3ff30f3fc3cfc0ffc03c0c0f0f03ffc0f
noncomputable def c2365trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c2365trrl c2365trrr
noncomputable def c2365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2365trl c2365trr
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2365t⟩
theorem c2365tlll_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tlll.values = true := by
  decide +kernel
theorem c2365tllr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tllr.values = true := by
  decide +kernel
theorem c2365tll_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2365tlll c2365tllr (by decide +kernel) c2365tlll_closed c2365tllr_closed
theorem c2365tlrl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tlrl.values = true := by
  decide +kernel
theorem c2365tlrr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tlrr.values = true := by
  decide +kernel
theorem c2365tlr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2365tlrl c2365tlrr (by decide +kernel) c2365tlrl_closed c2365tlrr_closed
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2365tll c2365tlr (by decide +kernel) c2365tll_closed c2365tlr_closed
theorem c2365trll_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trll.values = true := by
  decide +kernel
theorem c2365trlr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trlr.values = true := by
  decide +kernel
theorem c2365trl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2365trll c2365trlr (by decide +kernel) c2365trll_closed c2365trlr_closed
theorem c2365trrl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trrl.values = true := by
  decide +kernel
theorem c2365trrr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trrr.values = true := by
  decide +kernel
theorem c2365trr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c2365trrl c2365trrr (by decide +kernel) c2365trrl_closed c2365trrr_closed
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2365trl c2365trr (by decide +kernel) c2365trl_closed c2365trr_closed
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 16670788677
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cd3c0c8f0f1fc3c4f0cdfc0f3f031000c3f0300c0f000f1
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc0c3f0f0fcfc3f0cc38f30e0ccc8f332fcccbf30e
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 20510788677
noncomputable def c2367tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3f0f0ff3c3f3f0fccc3ff30000c3f030ff0c000f0
noncomputable def c2367tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f030fc3c3f3f0fcfccf3ff3cfc0f03c3cff0f000fc
noncomputable def c2367tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2367tlll c2367tllr
noncomputable def c2367tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c7ff31003c7f0f1fc0c7fc31ff3f3f3fcffff3f331
noncomputable def c2367tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff334f0cdfc334fccdff037f30dfcfc7fff1fc037ff0d
noncomputable def c2367tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2367tlrl c2367tlrr
noncomputable def c2367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c2367tll c2367tlr
noncomputable def c2367trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccbfc323cccbf3323c0cbf032fcf34ffcdfff34fc32
noncomputable def c2367trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff03bf00e0f038fc0efffc8300efc3cbfcf2fcfc8f00e
noncomputable def c2367trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2367trll c2367trlr
noncomputable def c2367trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffccefcf3bffce3fc3bff0e3cc3bf30e0fc3bf0ce
noncomputable def c2367trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfcf33ffccfcff3f0f0fcfc3f3c0fff03f030fffc3f
noncomputable def c2367trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c2367trrl c2367trrr
noncomputable def c2367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2367trl c2367trr
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2367t⟩
theorem c2367tlll_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tlll.values = true := by
  decide +kernel
theorem c2367tllr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tllr.values = true := by
  decide +kernel
theorem c2367tll_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2367tlll c2367tllr (by decide +kernel) c2367tlll_closed c2367tllr_closed
theorem c2367tlrl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tlrl.values = true := by
  decide +kernel
theorem c2367tlrr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tlrr.values = true := by
  decide +kernel
theorem c2367tlr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2367tlrl c2367tlrr (by decide +kernel) c2367tlrl_closed c2367tlrr_closed
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c2367tll c2367tlr (by decide +kernel) c2367tll_closed c2367tlr_closed
theorem c2367trll_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367trll.values = true := by
  decide +kernel
theorem c2367trlr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367trlr.values = true := by
  decide +kernel
theorem c2367trl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2367trll c2367trlr (by decide +kernel) c2367trll_closed c2367trlr_closed
theorem c2367trrl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367trrl.values = true := by
  decide +kernel
theorem c2367trrr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367trrr.values = true := by
  decide +kernel
theorem c2367trr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c2367trrl c2367trrr (by decide +kernel) c2367trrl_closed c2367trrr_closed
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2367trl c2367trr (by decide +kernel) c2367trl_closed c2367trr_closed
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 110788677
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4c3c00c3c30c0f3c31
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff3e330f33e30cbc320cf8f3e
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 174788677
noncomputable def c2369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fcf8cc30cf8c32f0c8f3e33340f1c034c3c00c3c30f0c7ccd
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2369t⟩
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  decide +kernel
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 238788677
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c3030f3c31
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcf8c03330f33ef0cb03e0cf8f3e
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 430788677
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337f3cf0c40f1f0f033c00c3c3030f0f3c
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc0330fbc3ef0c8cf2f3c833e
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 494788677
noncomputable def c2372tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e39ce73200788e59cc801e32967320078cb39cc801e201cb3200788e52cc8000000006012728000180000a0001230078ca52cc8
noncomputable def c2372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12ccad54003cb39645000f9ce59140548072b550001294acf40038e596450000000ca04a938003615000a394acb4003ca59645
noncomputable def c2372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726788997761) c2372tll c2372tlr
noncomputable def c2372trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12cb2a78000665638200012959e58054806ca9e000f9cca3640548000382000e394a364003ca528d9000f2cca3640004a56382
noncomputable def c2372trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7ca5295b002b9ce64cc055807295b001e394a56c00aca59933000a3959698a9a8003933002a39664cc00acb39933
noncomputable def c2372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108186270) c2372trl c2372trr
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108211029) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce659cca591cb39cca5994a521ca401c80018000), (unpackWindows 5 3 5 0xa92a4e001c0028000), c2372t⟩
theorem c2372tll_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tll.values = true := by
  decide +kernel
theorem c2372tlr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tlr.values = true := by
  decide +kernel
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726788997761) c2372tll c2372tlr (by decide +kernel) c2372tll_closed c2372tlr_closed
theorem c2372trl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372trl.values = true := by
  decide +kernel
theorem c2372trr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372trr.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108186270) c2372trl c2372trr (by decide +kernel) c2372trl_closed c2372trr_closed
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108211029) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 558788677
noncomputable def c2373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf3ef0c833efcf80f13334c3c00c3c30f0c7ccd
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2373t⟩
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  decide +kernel
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 750788677
noncomputable def c2374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cfbc320cfbf3e3337c3103c4c3c00c3c30f0f3ccd
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2374t⟩
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  decide +kernel
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 814788677
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030f00f1
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 878788677
noncomputable def c2376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef3340f13334c3c00c3c30f0c7c32
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2376t⟩
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  decide +kernel
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 1342788677
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33c00cf3033c30cf3003c000c3f030000f0303c
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2fc33430323c0c8f00dfc0c400f1c03c4f0cd
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cffccf800cfc033f333e0c0fb303e0ccf8f33e
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33f3ccf3f33fcccf0333f0ccf3333c3ccf
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245967) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245967) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 7742788677
noncomputable def c2378tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f3f03cff3c3f3f0fffc3f330ffcc3fc30000c3f03000cc3f0f0
noncomputable def c2378tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfcfcff0ff3cffcf3f0fc3ccf3f33cff0f0033c0ccf03f3c
noncomputable def c2378tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c2378tlll c2378tllr
noncomputable def c2378tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff13c0340cf1ff3c7f3f1ffcc400f1fc0c7fc31fccc7f0f1
noncomputable def c2378tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fccd3cf34f0cdfc334fccdfcc34ff0d3f037fc0d3cc37ff0d
noncomputable def c2378tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2378tlrl c2378tlrr
noncomputable def c2378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2378tll c2378tlr
noncomputable def c2378trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c8f0f2fccc8ff32ffcc8fc32ff0c8f0323ff37ffcdfc0c8f332
noncomputable def c2378trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e0f0fbfff20c0f8f03e3cfcbf3f20f3c8fcf2ff3c8fff2
noncomputable def c2378trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2378trll c2378trlr
noncomputable def c2378trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3feffffbff3efc3fbfcfefccf83f3eff0f8333e3ccf8ff3e
noncomputable def c2378trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ffccf3cf3ff3cf0333c3ccf0c33cf0cffc33cfccf
noncomputable def c2378trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c2378trrl c2378trrr
noncomputable def c2378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c2378trl c2378trr
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2378t⟩
theorem c2378tlll_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tlll.values = true := by
  decide +kernel
theorem c2378tllr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tllr.values = true := by
  decide +kernel
theorem c2378tll_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c2378tlll c2378tllr (by decide +kernel) c2378tlll_closed c2378tllr_closed
theorem c2378tlrl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tlrl.values = true := by
  decide +kernel
theorem c2378tlrr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tlrr.values = true := by
  decide +kernel
theorem c2378tlr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2378tlrl c2378tlrr (by decide +kernel) c2378tlrl_closed c2378tlrr_closed
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2378tll c2378tlr (by decide +kernel) c2378tll_closed c2378tlr_closed
theorem c2378trll_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trll.values = true := by
  decide +kernel
theorem c2378trlr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trlr.values = true := by
  decide +kernel
theorem c2378trl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2378trll c2378trlr (by decide +kernel) c2378trll_closed c2378trlr_closed
theorem c2378trrl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trrl.values = true := by
  decide +kernel
theorem c2378trrr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trrr.values = true := by
  decide +kernel
theorem c2378trr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c2378trrl c2378trrr (by decide +kernel) c2378trrl_closed c2378trrr_closed
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c2378trl c2378trr (by decide +kernel) c2378trl_closed c2378trr_closed
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 14142788677
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc334f032fc037f031003c4f0cd3ccf3f03c0ccf0303c000c3f0303c0f3f33c
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff033fcf0fffc3fc3cfffccf8333e3ccf8f03e3c3cbf0f2fc0f830ff
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 16702788677
noncomputable def c2380t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcff0f3fcfcfffccf8333e3ccf80cfffc33400f13c334303c000c3f030fc0c4f032
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2380t⟩
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380t.values = true := by
  decide +kernel
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 20542788677
noncomputable def c2381tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc0fff033fc3cff3f3fc03fc0303c000c3f03000fc003fc
noncomputable def c2381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33e0c3f8f0320ccf8f33e03fc4f0cdffff3f031003c7f0cd
noncomputable def c2381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2381tll c2381tlr
noncomputable def c2381trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffe033fff3fe0fff8fffeff3f833fefc3f83cfe3f3f8f3fe
noncomputable def c2381trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3f3fffcff00ffff3ff
noncomputable def c2381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15615) c2381trl c2381trr
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2381t⟩
theorem c2381tll_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tll.values = true := by
  decide +kernel
theorem c2381tlr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tlr.values = true := by
  decide +kernel
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2381tll c2381tlr (by decide +kernel) c2381tll_closed c2381tlr_closed
theorem c2381trl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381trl.values = true := by
  decide +kernel
theorem c2381trr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381trr.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15615) c2381trl c2381trr (by decide +kernel) c2381trl_closed c2381trr_closed
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 1285196677
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c7c3c33f3cfc03c30f000c3030f0c0c3c
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc32f03830fffc4ccdf3c43f13fc7ccd
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 1291596677
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f130c7c3103c4c3c33f00f000c3c30c3c3cfc
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0e0c3f30ff3370323fc7ff13337c32
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 1301196677
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cfcf3f3c31c3c0c3c00c3c3003c3c3c
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03830f3c3fccd3fc7ff13337c32
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 1304396677
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c7cfcf0c4cf1f0f30f030f3c3000c303003c0cfc
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3fccdf0cbc0dffc4c0d3337c0e
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 1307596677
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc30c7c31c3c0c3c00c3c3003c0cfc
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ef03830f00cbc32ffc4ccdf33400e
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 1310796677
noncomputable def c2387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf133f3cfcf0c70f030f3c3000c303003c3c3c
noncomputable def c2387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3fccdf0cbff10fc4ff13337c0e
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2387t⟩
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tl.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tr.values = true := by
  decide +kernel
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 1317196677
noncomputable def c2388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c70f000c3c3003c0c3c
noncomputable def c2388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff0f830f3c3fccd3fc7ff13337c32
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tl.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tr.values = true := by
  decide +kernel
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 1320396677
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c70f000c3c3003c0c3c
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff0f830f3c3fccd3fc7ff13337c32
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 1323596677
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c70f000c3c3003c0c3c
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff0f830f3c3fccd3fc7ff13337c32
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 1333196677
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c70f000c3c3003c0c3c
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff0f830f3c3fccd3fc7ff13337c32
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 1336396677
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c70f000c3c3003c0c3c
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff0f830f3c3fccd3fc7ff13337c32
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 1339596677
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff103c43f1fff3cfc3ff3c3130f03f0cfc00f000c3c30c3c0cfc
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ffff83fe3ff830f33f83f2f0f8fcd3337ccdf0cbcfe
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 1342796677
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f1f3f3c31c3c703c30f00f000c3c30c3c0cfc
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfcc3cf0ffc3fc32f0fbccdffc4ccd30c830f
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 2561996677
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30ff337c32cc3c0f1c3c4c3c00c3c30f0c4ccd
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 3841996677
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c3030f00f1
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00ff0c80f2c3cb00f
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 5185996677
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4c3c00c3c3000f3c31
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0c330cbc32030c30f
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 5249996677
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cdc3c400dc334031f0c7c3000c0c3030f00f1
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc30c30fcc3cf03fc0c303000f003cc0c0c3
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 5505996677
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa9b8072565000a3965894002ca5962500019964a04a9380002810000000ca04a9380037150153294b3400548072cd00152394b340002800048c00000000601272800018000012ccb300002cb324e4
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x152392a97c054ca4aa5f002129664cca9a4a5292b002039664cca9a000393b2a6801ca4ac0004b2c817015201ba87c0548e59bca2a6f2949594054800038201532966f28a9a0e5292b
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728951498085) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94b239665994a521ca401c80018000), (unpackWindows 4 3 5 0x152549c0028000), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728951498085) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 5633996677
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fc30c30f3c3ff32f0c83323cc80c3
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 5825996677
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc3cfc3203cc30f33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 5889996677
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c3030f00f1
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00f00cc0f3c3cf00f
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 6273996677
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3c0f33fcbff2c3cfc323337ccdf0c4030f0c0c3c03c43f2
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 7681996677
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c3c4fc3cff0f3f031fc0f00c3c000c3f0300c0f03c3c
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3ff3320cc3cf30ffc0c833323c337f0cd3c0c8f332
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 9089996677
noncomputable def c2405tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaec33b0177f8e739b85dff39ce6e177f80039b8000000006016728000180000a000163177f80739b8
noncomputable def c2405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa37618b4000619d715000186436840006190281022aec317d0ab380002810000000ca04ab38003715
noncomputable def c2405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3685797568) c2405tll c2405tlr
noncomputable def c2405trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaef39cddf6abb807377daaee39cddf6abbce6efe100118676ae6abb806efe1aaee39bbf84000619d76d
noncomputable def c2405trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x455739bb17c0043b0c857455639bb17c0003b0c81745563762ec9155cdd8bb20000ceb900c055806ec1f
noncomputable def c2405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232386) c2405trl c2405trr
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37259937325) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc33b37606ec4e731ce601ce7370e6e00dcec300018000), (unpackWindows 8 3 5 0xaaee045515580ab0010559c0028000), c2405t⟩
theorem c2405tll_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tll.values = true := by
  decide +kernel
theorem c2405tlr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tlr.values = true := by
  decide +kernel
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3685797568) c2405tll c2405tlr (by decide +kernel) c2405tll_closed c2405tlr_closed
theorem c2405trl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trl.values = true := by
  decide +kernel
theorem c2405trr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trr.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232386) c2405trl c2405trr (by decide +kernel) c2405trl_closed c2405trr_closed
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37259937325) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 9153996677
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc66e1940003996ca1000a3859cb400059db81500016748a04ab380038150000c65b284ab380002810032e63376000cd9ccdd8000b0b3b720000000018059ca0000600002800058c0032c6337600000003281
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x459ccb570010c632d5c004398cb5700010b3a45c00033704030000edc100c0558070b1f0010e66eb0805580003820010c66eb0808ad9cc66d022ac6319b408ab98c66d022b0b399b400459dbac2
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60405861) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1676dccdb19b1c2c01c216759cc7318c6300018000), (unpackWindows 5 3 5 0xab0010559c0028000), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60405861) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 9345996677
noncomputable def c2407tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb6635507153000014e4082c30000585020b0c2d98c341c54c00000850203000000000000c00b1c50000030000000e4080c00000500000b0c
noncomputable def c2407tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2d98d07155500b663715555402d98e15555500b6630d5555402df5cc49a84e0b6630000d5402d98c00d55500b66355555540
noncomputable def c2407tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200538549851440) c2407tlll c2407tllr
noncomputable def c2407tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4080c5012df5cc49a2e1052c7000005010000000031404000541c321482d98da8555500b66370c855402d98d26a15500b7d741c30b84
noncomputable def c2407tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14b7dc3215d04000585070c2d14b7d268e5d0400050d070c2d14b1c00034054000049a3901500001c3214054b7d755070c2d
noncomputable def c2407tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1891927297) c2407tlrl c2407tlrr
noncomputable def c2407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200537158276416) c2407tll c2407tlr
noncomputable def c2407trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x172d96a1423715cb65c5508dc572d9855423715cb64c8508dc572d90d5423715cb65070c8d2452df49a8505d5cb6400d08dc572d955542371
noncomputable def c2407trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cb65a855423572d941c5508d5cb64c855423572d97155508d5cb6400d5423572d90d55508d5cb655555423572d98555508d
noncomputable def c2407trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1423526107773) c2407trll c2407trlr
noncomputable def c2407trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x321408037d72e141c64c9f5cb70c4996a00001a390200df5cb0d0719320052da3907c88014b32141f220052da8507c89f5cb55071932
noncomputable def c2407trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x52da85071fdf5cb71541c677d72e1550719df5cb0d541c670052c00d0707c000531268e2f14b7d070c497df5cb55541c67
noncomputable def c2407trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1103303191) c2407trrl c2407trrr
noncomputable def c2407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1421634176770) c2407trl c2407trr
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91118966953793) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 29 3 6 0x126a170c86141c55070341c31269a85532155071585555c55555554355500355c3126a140c85085541c55055540355068e4000d049a39070c85020e4080000c0000), (unpackWindows 8 3 6 0x14b7d72d92df5df5cb0052c52c7000140000), c2407t⟩
theorem c2407tlll_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlll.values = true := by
  decide +kernel
theorem c2407tllr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tllr.values = true := by
  decide +kernel
theorem c2407tll_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200538549851440) c2407tlll c2407tllr (by decide +kernel) c2407tlll_closed c2407tllr_closed
theorem c2407tlrl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlrl.values = true := by
  decide +kernel
theorem c2407tlrr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlrr.values = true := by
  decide +kernel
theorem c2407tlr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1891927297) c2407tlrl c2407tlrr (by decide +kernel) c2407tlrl_closed c2407tlrr_closed
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200537158276416) c2407tll c2407tlr (by decide +kernel) c2407tll_closed c2407tlr_closed
theorem c2407trll_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trll.values = true := by
  decide +kernel
theorem c2407trlr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trlr.values = true := by
  decide +kernel
theorem c2407trl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1423526107773) c2407trll c2407trlr (by decide +kernel) c2407trll_closed c2407trlr_closed
theorem c2407trrl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trrl.values = true := by
  decide +kernel
theorem c2407trrr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trrr.values = true := by
  decide +kernel
theorem c2407trr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1103303191) c2407trrl c2407trrr (by decide +kernel) c2407trrl_closed c2407trrr_closed
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1421634176770) c2407trl c2407trr (by decide +kernel) c2407trl_closed c2407trr_closed
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91118966953793) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 9473996677
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xab3800371500014665c5400051902812ace0000a04000000328100013750a0407bcdd99b8000aea33300002800058c00000000601672800018001ef46666e0002e66ecd0
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15601ba87c000666ea1f0000ccb900c0003b2e4030000ea3205c003bb3375d01560000e080028dd462d000eccbae84003bb2eba1000ecccdd7400065c8382
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81630997) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9bb346646ea3b336666ecb9997666e00dcea300018000), (unpackWindows 5 3 5 0xab2ace001c0028000), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81630997) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 9729996677
noncomputable def c2409tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x25741a3a1480095cc68e8520000541a3a1482d98d55555500b6630d5555402d98ce5555500000531a3a1482d98c00d55500b66341a395302d98c00035500000500000b0c0000000000c00b1c5000003002d98cc68e54c0b66368e55540
noncomputable def c2409tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x968e8574100014341a38b4025755068e2d00001a3927094000068e850150000214214054025738c68e2d00002141e140400000000c50100001a392140402573a140b840095cc68e2e10025741a38b8414b1c0000140452c70000d015
noncomputable def c2409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22449234296) c2409tll c2409tlr
noncomputable def c2409trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14b000007025cb64e555423572d95555508d5cb65a395423572d941a38c855cb6400d5423572d90d55508d00025a3925dc572d9395423695cb6555508da572d90034236900025a3a1417572d968e323695cb6435508da572d931a38c85
noncomputable def c2409trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x95cb55541a672572c3550699c95cb39541a6700025068e497c00003a141e2700024c68e497c95cb68e31a6700001068e485c00004214090300000e49c240c95cb68e859422572c341a64e895cb5506993a00000e850240c014b00341a1f
noncomputable def c2409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164700063439162) c2409trl c2409trr
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40886622017) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x2142168e85541a0d068e31a55554e5550d555a39500355a3923a141555039540355000341068e31a39a38c0000c0000), (unpackWindows 8 3 6 0x5cb6402572572c014b0002452c7000140000), c2409t⟩
theorem c2409tll_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tll.values = true := by
  decide +kernel
theorem c2409tlr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tlr.values = true := by
  decide +kernel
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22449234296) c2409tll c2409tlr (by decide +kernel) c2409tll_closed c2409tlr_closed
theorem c2409trl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trl.values = true := by
  decide +kernel
theorem c2409trr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trr.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164700063439162) c2409trl c2409trr (by decide +kernel) c2409trl_closed c2409trr_closed
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40886622017) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 9793996677
noncomputable def c2410tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137fd6b5ac0000b0c3bb2137fe1d5ac04dfe3ad6b0137fbab5ac04dff0c3aac137f8003ac0000000006016728000180000a000163137f8075ac0
noncomputable def c2410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26e3ac3f840028e1872d026f8733f8409b8070fe1000187760540003998d250000000ca0400061d22812ace000e0540005618d25
noncomputable def c2410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735378932353) c2410tll c2410tlr
noncomputable def c2410trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12e662fa809bd6b587d01560000e08004e1ddbc2026f87561f409b8eb587d026f5ac3f8409bc30e675026e01d61f409bbab587d
noncomputable def c2410trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x135ac317c004e1ccc5f00123ac317c004bab0c5f00010c6920c000430e91700135862fa80003bb04830000cc6920c0558070c1f
noncomputable def c2410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222740970) c2410trl c2410trr
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41803255777) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x61ddac303861ccc56b5756a3ad70ea8075ad60eac07580070861d87300018000), (unpackWindows 6 3 5 0x9b80ab0012559c0028000), c2410t⟩
theorem c2410tll_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tll.values = true := by
  decide +kernel
theorem c2410tlr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tlr.values = true := by
  decide +kernel
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735378932353) c2410tll c2410tlr (by decide +kernel) c2410tll_closed c2410tlr_closed
theorem c2410trl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410trl.values = true := by
  decide +kernel
theorem c2410trr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410trr.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222740970) c2410trl c2410trr (by decide +kernel) c2410trl_closed c2410trr_closed
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41803255777) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 10049996677
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59d22812ace000e054ab380002810000000ca040006e09281000aedc3290002b2cedc8000000006016728000180000a0001630002c2cedc8
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x558070b1f01736732d5c0003b704830000cb3a45c00042ce9172e6b0b399b40558000382000a3859cb4002b9967652e6acb399b405cd9dbac2
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94222357) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2ced8e16732cedc003842ce659d67300018000), (unpackWindows 5 3 5 0xb90156559c0028000), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94222357) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 10113996677
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab380037150001265dc54000000328100012640a040003a92281000ae932f00002ddd4bc8000000006016728000180000a0001630ab38000281
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1775247c00052ee4830000e93205c055806e91f01560000e080005dc9382000ecbba894003d2eea25000a37498b400032ee483
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61437717) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d4bc997bba8374a97732ee00dce9300018000), (unpackWindows 4 3 5 0x156559c0028000), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61437717) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 10245196677
noncomputable def c2413tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0f333cc0f33f0ffc0c3cc3c3330fcc3c3000c30300cc3cf0
noncomputable def c2413tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0d3fc7ff133c40f1c3c7cf13cc4c31f0c73fcc3f3cfcfff3f31
noncomputable def c2413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2413tll c2413tlr
noncomputable def c2413trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xe3fcbff233c8f32fccbcf230c8032c0c8fcd3337ccdff37c32
noncomputable def c2413trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc0ff03f30f3f38ccef338f0e303bc0efc3bfce
noncomputable def c2413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2413trl c2413trr
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2413t⟩
theorem c2413tll_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tll.values = true := by
  decide +kernel
theorem c2413tlr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tlr.values = true := by
  decide +kernel
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2413tll c2413tlr (by decide +kernel) c2413tll_closed c2413tlr_closed
theorem c2413trl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413trl.values = true := by
  decide +kernel
theorem c2413trr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413trr.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2413trl c2413trr (by decide +kernel) c2413trl_closed c2413trr_closed
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 10251596677
noncomputable def c2414tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f31f0c4f31fff3f3cf3f0c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2414tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032ff34032f337f0d3334fcdf037ff13037cf1c3c4cf13fc4f0d
noncomputable def c2414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2414tll c2414tlr
noncomputable def c2414trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30e303bc0e003b3f2ffcb00ef3c80f2c3cb332f0c8332fcc83f2
noncomputable def c2414trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03f00f303c30fff383cecf3b0cefc380cef33800f
noncomputable def c2414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2414trl c2414trr
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2414t⟩
theorem c2414tll_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tll.values = true := by
  decide +kernel
theorem c2414tlr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tlr.values = true := by
  decide +kernel
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2414tll c2414tlr (by decide +kernel) c2414tll_closed c2414tlr_closed
theorem c2414trl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414trl.values = true := by
  decide +kernel
theorem c2414trr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414trr.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2414trl c2414trr (by decide +kernel) c2414trl_closed c2414trr_closed
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 10261196677
noncomputable def c2415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c2415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37cf1ffc7c0d3cc7f31fff0c31f0c40f1
noncomputable def c2415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2415tll c2415tlr
noncomputable def c2415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8f32fccbcf200c8c32f334fcdff37c32
noncomputable def c2415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ff33bfce303bc0efc38c0f
noncomputable def c2415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2415trl c2415trr
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2415t⟩
theorem c2415tll_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tll.values = true := by
  decide +kernel
theorem c2415tlr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tlr.values = true := by
  decide +kernel
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2415tll c2415tlr (by decide +kernel) c2415tll_closed c2415tlr_closed
theorem c2415trl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415trl.values = true := by
  decide +kernel
theorem c2415trr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415trr.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2415trl c2415trr (by decide +kernel) c2415trl_closed c2415trr_closed
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 10267596677
noncomputable def c2416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df3c7ff1f037f3130c7c313cc40f1
noncomputable def c2416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2416tll c2416tlr
noncomputable def c2416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bcf2ffc800e00cbc32f334fcdff37f32
noncomputable def c2416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ffce3c3bf0ef338c0f
noncomputable def c2416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2416trl c2416trr
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2416t⟩
theorem c2416tll_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tll.values = true := by
  decide +kernel
theorem c2416tlr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tlr.values = true := by
  decide +kernel
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2416tll c2416tlr (by decide +kernel) c2416tll_closed c2416tlr_closed
theorem c2416trl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416trl.values = true := by
  decide +kernel
theorem c2416trr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416trr.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2416trl c2416trr (by decide +kernel) c2416trl_closed c2416trr_closed
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
