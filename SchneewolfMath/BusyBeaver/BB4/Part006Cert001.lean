import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part006
noncomputable def c164M : Machine 4 := unpackMachine4 17693577207
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22bad6b6da20aeb5adb6882ba04b6da08aea5adb6882ba96b6da00020009b2800016a4dd008ae8009b18000000004000005a9371082ba0026c608ae812db68
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114d6dbfd410535b6ff5041404dbfd404525b6ff5041496dbfd400236dfc290020db7f0a400226dfc29000149b8804000013681100209b7f0a40450136ff5
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x130d6da9f810c35b6a7e043004da9f804c25b6a7e043096da9f88aeb5b6d52002000255688ae8136d52000800014280025a9353a22ba96db54804c0136a7e
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8db5278c00836d49e35774d6b5b6c00226d49e300209b5278d5dd00096db577404b5b6c04526d4ecf0114000120c1050000ea70114db53b3d5dd25ad6db
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1499748893827) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245865243394) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd6d92db01366da89b52d49b5ad4b5a04b40048000), (unpackWindows 7 3 5 0x105748ae8010041402280020000), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1499748893827) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245865243394) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 17699977207
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc003f00cf8300200308003300cf403010330430c00000000c0000040002
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 17715977207
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x200cf4c33d0f3040301033073cc1cf3000cc00f30030c00000000c0cc3000001
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fc033f300ccc33e000cc003fcf3080cc20f30830c2cc00800c2cc308033e
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 17725577207
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cad8000302000800014280000134711001c9a76ca40e50134eed000149c58e0000000220100000000401cad8009a18000800268a00004e2c201
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x452699fef01149a67ffc0e50000da701149a4f71c00726938db03ac04d27d95b3000048322b604d3338007000955222be04d33980450000483
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 623318322) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1344d2749c40048000), (unpackWindows 6 3 5 0x1cad800e039402280020000), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 623318322) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 17664785207
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3002cc008033d30cf40002cc30000010000000c00c3000301
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfcc033000fcc03f0f30b3cc20c30b30c2033080033
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 17667993207
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30cdbbb77602336eeddd820cdbbb776000014eddd019b953b75380000eeddd019b90009550000800268c20cd8009a18c336002686000053b7710000000004000003bb7710233600268619b93bb7538
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x419dbbbbb778676eeeedc337dbab1248cdf6eac498337dbab12404676eeeed833604ab1240000134811233604ab124000000220183374eddd830cdd3b77600001dbb88070cd812ac49
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 605007083360) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc337dbba5d88cd8134976002000259480023bb763a00094edd8e88cdf6ee97666f0eedd8a8002000060a66f000258aa0cd8000302041804d3bb77860134eedc3360000c099bc53b762a
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1189a7777f786269dddf0119777777c008269dbb366f09a76ecf7865dddddf66f17776ecc0025dddbb300217776ecc1060000da766cc000120c0460000483de18000369c002269dbb3
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3353699633526) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18791747309) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4d3b77769dbbbb70269dbb80048000), (unpackWindows 10 3 5 0x30cdc19b2336cde00086f0c041802300020000), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 605007083360) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3353699633526) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18791747309) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 17671193207
noncomputable def c170tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc8543a364e4050a78e8d9390000040002563032150e4dd38a0c85459374e2800000e8d9390043210002561840c840009586000005a364e10000000000080000003a364e1029e1000095861a32100025618
noncomputable def c170tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x840100002364e1005a3215a364e6810c8568d939a103215a364e6850a780000100503213a364e6868c84e8d939a2150a3a364e683215168d93901429e5a364e4010c84e8d939a2150a5a364e68
noncomputable def c170tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1513508416) c170tlll c170tllr
noncomputable def c170tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2150a8d939a7900432364e8e15a3214dd39a5110c85374e694503214dd39a51321500009296443218d939a5140c86364e6944c8543a364a3950a7802564044c8548d9390293215168d928e5a3218d939a51
noncomputable def c170tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x50a7a364e4e35429e0095938d7903002568e14a68c0095a38585a3002568e14010c0095a3850103002568e14a68c8d93a38551032364e8e15e40c8d93a38585a32364e8e15440c0095a385
noncomputable def c170tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4451961381765) c170tlrl c170tlrr
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 9801745) c170tll c170tlr
noncomputable def c170trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc85a39374c3a3216964dd30e9429a5a364c3a0001168d930ea15105a364c3a3216968d930ea15103a364c3a50a68e8d930ea150a00001e2640c8400001808000400000c0a00010e8d930e8c85a3a364c3a
noncomputable def c170trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1e10600000903321180000240d03210095948e68c86364e523843210095948e68c840256523a150a2568de6610c86364e5238a79000024c5a68c8402565138001000024c5a8542993a3799903218d93948e
noncomputable def c170trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 460839481218126) c170trll c170trlr
noncomputable def c170trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xa7902568d93350a6895a364cc00102568d9333216993a364cc00042568d9338544095a364ce151064e8d93329e4193a364cc000464e8d933010300000849de40c000021270004193a364cd429a64e8d933
noncomputable def c170trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x85429939375ee150a2564dd7b85a3095a3859e168c64e4e17785a30959385dc010c2568e1675103095a3859ca68c64e8e1670043193a3859d440c64e8e16785a3193a3859ca68c2568e167
noncomputable def c170trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 220289500240179) c170trrl c170trrr
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1151051237635) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184185377523202) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x2568d93a359374e4dd5a364e8d900958959364e4e364e000240000), (unpackWindows 20 3 6 0x68c85032110c85429e32169429a32150a79085440001085a30a68c79031440c01030010c85428a784000100000), c170t⟩
theorem c170tlll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlll.values = true := by
  decide +kernel
theorem c170tllr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tllr.values = true := by
  decide +kernel
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1513508416) c170tlll c170tllr (by decide +kernel) c170tlll_closed c170tllr_closed
theorem c170tlrl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlrl.values = true := by
  decide +kernel
theorem c170tlrr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlrr.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4451961381765) c170tlrl c170tlrr (by decide +kernel) c170tlrl_closed c170tlrr_closed
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 9801745) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trll.values = true := by
  decide +kernel
theorem c170trlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trlr.values = true := by
  decide +kernel
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 460839481218126) c170trll c170trlr (by decide +kernel) c170trll_closed c170trlr_closed
theorem c170trrl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trrl.values = true := by
  decide +kernel
theorem c170trrr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trrr.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 220289500240179) c170trrl c170trrr (by decide +kernel) c170trrl_closed c170trrr_closed
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1151051237635) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184185377523202) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 17674393207
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72b32dd6d020accb75b4000012dd58e00005b7563822b32dd6d01cac800991882b200264600005b75610000000004000004b7561022b200264600020009928
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc15badb795cac8000302cc1404cb7940456eb6de50395badb7940000132711011404cb794000000220172b36dd6d020acdb75b400001bab08040e50132de5
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596156832576) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82b3bada1b9593000048322b204ca1ba0ac813286e22b3bada1b9598000954a56612dd55680025b75532000800014280024b75532001c00255295985b7555a
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1155b6f35f30556dbcd756615b6eaac045265bcd7cc14996f35d598265baab00095b6eaac002265baab0394000329f3050000ca7001c996eaac00756dbaab
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18522047619) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245328372482) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xadb6996f75b5b7596ea04c80048000), (unpackWindows 10 3 5 0x20acb95922b2acc0007660a039402280020000), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596156832576) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18522047619) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245328372482) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 17677593207
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20ad812dc4822b696b712000053b774000018eddd008ad812dc4822b600268620ad8009a180000000040000053b771000018eddc400020009a28
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114d6e3bb41050134eed011496e3bb410525b8eed0001dbb8804000013481122b6d6b71220adb5adc48000000088040450134eed
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245636316232) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114000120c8ada5b897622b6d6e25d95b3000048300098edd4e8008000955282b60000c08002000050a00094edd4e88ad8134976
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56e4d6b5b8c045371dddf56e404b5b8d5b925ad6e30020dc76ead5b900096d300089a76eac008269dbab0008dc76eac045269dddf
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70061657511) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70117986029) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6e3a9a75adc25b8c76f4edc09a35ad4b5a04b40048000), (unpackWindows 7 3 5 0x1056c8ad8010041402280020000), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245636316232) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70061657511) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70117986029) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 17687193207
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2433553272ae0000c08002000050a011499433740454210cdd011528433740e50132cdd00019ab08040004b3563800000008805cab8009918000000004000004335610000800264a00000132711
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1152866f5c0452659bd7001c9966aac0024219aab00092866aac0454219bd70114000120c8ab813286655cc000120c8abca10866001c00255288abc21086622ae99421980e50000ba7
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 615732530) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x996650cc219966b0cd40992650942108400048000), (unpackWindows 6 3 5 0x1cab800e039402280020000), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 615732530) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 17690393207
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x859384010000002544045029f24d3546840a7cd34d51a000000000840100001485939000004512754580000000000801029f0002541800010000950a1029f00935468
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x40a7cd3546928000452164a3a40a7c02546929029f24d51a4a40a7c00001808000400000a0a01028025485f4040a24d5217d01028d35485f400045128962a
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1238700049) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x40952164aca7c600000903004280000240c040a00001f2710a7c02544a18429f24d5128600041449d2948010a2544a27e00428d51289f8429f34d51286
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x458d512762c040a25449f7701028d5127ddc011625449d8b29f68d34d354c010a25485f6729f680009354ca7da00934d5329f68934d354c010a35485f67
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 69613410603) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 68719626834) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x35484952151275485934d50935400950d51225448d34d24d34024d000240000), (unpackWindows 6 3 6 0x40a7c001001028010a000100000), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1238700049) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 69613410603) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 68719626834) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 17693593207
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x220122be04b69808afa5ada6022bed6b69800020009a280000000040000053b771082b6002686000053b7740
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22be04d3128002000050a00094edd4e804535b4efd000004d20441050134eed011496d3bf60ad8000302
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124707329) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8269dbab56cc000120c04500004830414000369c8ada5b497622bed6d3128008000955222b604d25d88adb5b4976
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114da4bfbc045369dddf01149a4bfbd5fc35ad6d357f00025b4d5fc012d6d357f096b5b4c045269dddf
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 594140075) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596905774154) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xda7534ed3b76b6896d009a35ad4b5a04b40048000), (unpackWindows 7 3 5 0x457e0ad8010041402280020000), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124707329) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 594140075) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596905774154) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 17699993207
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x66e600255400020009a3000014eddd020cd8009a180000000040000053b7710233600268619f98009528
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41804d3bb60cf812accd011804d3bb60cd812accd0001dbb88040000134811233604ab3348cf812accd
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c176tll c176tlr
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4189567ffc1062559fef01189567ffc046269dddf00089a76ecc008269dbb301189567fbc0460000483233604d27d99b30000483233e04aa798002000060a00094edd8e80080009652833e04aa7981060000da7
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2254186742530) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x134ed3b7026804a80048000), (unpackWindows 9 3 5 0x419f233f066c8cd8010041802300020000), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2254186742530) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 17719193207
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2473553272ae0000c08002000050a011499473740454631cdd011528c73740e50132cdd00019ab08040004b3563800000008805cab8009918000000004000004735610000800264a00000132711
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11528e6f5c0452659bd7001c9966aac0024639aab000928e6aac0454639bd70114000120c8ab81328e655cc000120c8abca318e6001c00255288abc6318e622ae99463980e50000ba7
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 615732530) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x996651cc639966b1cd40992651946318c40048000), (unpackWindows 6 3 5 0x1cab800e039402280020000), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 615732530) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 17722393207
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x449f5ca321146c02526518000400000a0a00e2802527dd4e29d0000060200011246150a800000000840100001f5cc10040004000252280000000000800e29d000252180000127d730e0000000948e11
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x45094916e1c011425265b8700e280000749c000e2527d72b00428949f757c429d0094917e29d180000240c01142526616e0001126615148451b0094996600428949185d8010a00000903
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 60129692234) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x949f2526527d7009489491000240000), (unpackWindows 7 3 6 0xe29d00450000e00e28010a000100000), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 60129692234) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 17725593207
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2000050a00092dd54c80000132711039404cb795cac800030200012dd58e0000000220100000000401cac8009918000800264a00006eac201
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114995fbdc007265baab0114996f35c0452651ee7564c000120c0450000483001c00255288ae8132bde22b204ca3b80e50000ca7
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596599057350) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x265b96ea04c80048000), (unpackWindows 6 3 5 0x1cac800e039402280020000), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596599057350) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 18944641227
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0020308033033000100000c00030301
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 18944649247
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0020308033000430100000c0033000d
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 18944657247
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0020308033000430100000c0033000d
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 18944665247
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0020308033000430100000c0033000d
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 18944689247
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0020308033000430100000c0033000d
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 18944705247
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0020308033000430100000c0033000d
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 18944729247
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00080c200cc0010c040c00000c00033003d
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 18944737247
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301000700130040cc00000c0c3030cc
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30803330cf0023c0403d00080c2
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 18944745247
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0403dc004301cc040ccc3330c000000c03300001
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc033c0ccc33030b0c2ccf40023008cc2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 18947841267
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20038033000430100000c00330002
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 18951041267
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20038033000430100000c00330002
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 18954241267
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20038033000430100000c00330002
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 18957441267
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20038033000430100000c00330002
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 18963841267
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20038033000430100000c00330002
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 18967041267
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20038033000430100000c00330002
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 18970241267
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20038033000430100000c00330002
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 18973441267
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20038033000430100000c00330002
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 18983041267
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301000700130040cc00000c0c3030cc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f803330cc0c23c04002c00b0c2
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 18995841267
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c200f8033000430100000c00330002
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 19005441267
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00000c00f00ccc
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3f83c20c04002030803e
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f300ccc33f0cccf3
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 18944641327
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0333c0c0c30f0c0f0000c00003000300c0c
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c200cc0020c080c2ff30001f3303cc3f30301
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300ffcf30fccff3fccc0f3f0cc3333ccccf3
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 18944641347
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200ccc33000430100000c00330002
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 18947841367
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc08030103c0400020033030cc0000000c000f000001
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003cc003f0c0fc303300f08030e000ccf033
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 18951041367
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x200c08030103c0400c10033030cc0000000c000f000001
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc00f3000fc303f000cc303300f08000e00c38f033
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 18954241367
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc08030103c0400020033030cc0000000c000f000001
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003cc003f0c0fc303300f08030e000ccf033
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 18957441367
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc08030103c0400020033030cc0000000c000f000001
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003cc003f0c0fc303300f08030e000ccf033
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 18963841367
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f33fcc3333ccc0f30c0cf0303c000000c000300cc
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc38c0ef03830e03083c20c040020c0800e
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f33ccff3330cfc330ccc0f3
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 18967041367
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x80c0100c040f010033030cc0000000c000f000001
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc00f3000fc303f000cc30330030803c200c38f033
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 18970241367
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c043cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30e3c3bf0e0038c0e0c080c20f0bc0e
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300ffcf30fccff3fccc0f3f0cc3333ccccf3
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 18973441367
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x43cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff0e00ccc330f0830e00083020308f0e
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03f33cfcf33ccff3303cc3f3
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 18983041367
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1c000430cc0033300cccc33003c0c0f0300c00000000c030300c3c0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30730c133c043f01cfc07330103c04c30100c0703010cc070f01
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f8033e00f0b03c230f0800c2c030b030230008030230c08c0c2
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff000ff003f0c0fcf033003cf003330cf800330c0cf00f3
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 18989441367
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00000c00f00ccc
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf80c20c040020c083c2
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf330cfc3303cfcf3
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 18995841367
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x43cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff3e00ccc330f0833e00083020308f3e
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03f33cfcf33ccff3303cc3f3
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 18999041367
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x8030103c040cc10033030cc0000000c000f000001
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc00f3000fc303f000cc30330030803c200cf8f033
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 19002241367
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040023f33fcc0004cccf3303c000000c003303cc
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8cfef3f83fe3cfbf3e03083c20cf80fe
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f33ccff3330cfc330ccc0f3
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 19005441367
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x43cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff3e00ccc330f0833e00083020308f3e
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03f33cfcf33ccff3303cc3f3
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 18944641387
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00000c00f00ccc
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300ccc33f0cc0c20c040020c083c2
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcfff300ffcf3fccc0f333cc3f3
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 18944657427
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300103f30fc00070c00003c000300c3c
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30803330cc002cc04f0130340c2
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 18944737427
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c010c070fc0007001c300c3c0003c0003000fc
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c2c308033f0f40023c07f0130f7002
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 18944649447
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04001c004c01c3000fc000300003030fc
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30803330cf0023c04c0d00080c2
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 18944657447
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c0040fc00000c0c3030fc
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03330cc0c23c04c0d000b0c2
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 18944665447
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c040fc00000c0c3030fc
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03330cc0c23034002c00b0c2
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 18944689447
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30070fc000700100f303c00000c0c3000fc
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c200ccc33000b002cc04f0130340c2
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 18944729447
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00080c200cc0010c040c00003c0003f0c3d
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 18944737447
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc07001f00430103f30fc00000c0c300001
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30803330cf002fc04c3d00080c2
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 18944745447
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc04c3dcc070010c04f01c3f3cc003f30c000000c03300001
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc0cfcc200ccc33c30bc02030bf3dccf4f3d0008cc2
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 18947841467
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04001c004c01c3000fc000300003030fc
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303803330cc0c23c04002c00b0c2
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 18951041467
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c0040fc00000c0c3030fc
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03330cf0c23c040020308c0e
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 18954241467
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c040fc00000c0c3030fc
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03330cf0c2000b0020308c0e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 18970241467
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f0038c0e00cc30100080fc00000c000040c2
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 18983041467
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc07001f00430103f30fc00000c0c300001
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f803330cc0c2fc04002c00b0c2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 18944641527
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x203080013ff3ffc0c04cfcf3f03c000000c003f03fc
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc3300ccc3300fc0ff
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 18947841547
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003800203080ce03040010c0403c00000c003f03c1
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 18954241547
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc0ce030800e00cc3010f040fc00000c00004002
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 18957441547
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f03080ce00cc3010f040fc00000c00004002
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 18967041547
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f03080ce00cc3010f040fc00000c00004002
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 18973441547
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330800ce0000803c103f0400c20000403fc03ff00cc00000000c0003f00301
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc3ff30f3cc33f3000fc033303ccc003300f380fce0c0cc30f3
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 18999041547
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f03080fe00cc3010f040fc00000c00004002
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 18954241567
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20c040020308cfc00000c003f0001
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f30fcc3303383ce00cfc33
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part006
