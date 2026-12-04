import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1930M : Machine 4 := unpackMachine4 5685575217
noncomputable def c1930tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x3b14e9e773ca872bac9e773ca83b3ac9e773ca872a8c9e773ca83b14e002d3ca862a8c9e773ca862bac9e773ca872bac002d3ca872a8c002d3ca862bac002d3ca800000dcf31180000000000018000000b4f3118062a8c002d3ca83b3ac002d3ca8
noncomputable def c1930tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xa3154cee79db1eb154cee79db15395d05a79db1a315d05a79db1eb15d05a79db101d9d05a79db1eb15405a79db100000cee7989da315405a79db1000009e623281000079e773cb000000000032810000005a7989d5395405a79db1
noncomputable def c1930tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30067735728) c1930tlll c1930tllr
noncomputable def c1930tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x629ca00016ed25758a00016ed26758a00016ed2000ecdcf3beaa000ec00008eaa000ecb4f3beaa5518a00016ed2000000006538201d8a05a79db901d8acee79db95395dcee79db1a315dcee79db1eb15dcee79db101d9dcee79db100000cc465382
noncomputable def c1930tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x5518ab4f3b9f65758ab4f3b9f6629ca000169f65758a000169f66758a000169f6000ec000169f6629cadcf3bed25758adcf3bed26758adcf3bed2629cab4f3bed25758ab4f3bed26758ab4f3bed25518adcf3bed25518a000169f6
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1497031066762962) c1930tlrl c1930tlrr
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1470411294875057) c1930tll c1930tlr
noncomputable def c1930trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x1d8a05a79747000079e62361701d9d00000b23000ecdcf3150f000ec0000050f000ecb4f3150f0000700003617000ecdcf3b9f66758adcf3b9f6629cadcf3b9f65518adcf3b9f6629cab4f3b9f6000ecb4f3b9f65758adcf3b9f601d8a00000403
noncomputable def c1930trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xa315400000b5beb15400000b5b6758adcf3ba4f5518adcf3ba4f5758adcf3ba4f629cadcf3ba4f6758ab4f3ba4f5518ab4f3ba4f5758ab4f3ba4f6758a00016a4f5518a00016a4f5758a00016a4f629ca00016a4f629cab4f3ba4f
noncomputable def c1930trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32482013976391) c1930trll c1930trlr
noncomputable def c1930trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x72bac9e7735673b3ac9e77356772a8c9e7735673b14e002d356762a8c9e77356762bac9e77356772bac002d356772a8c002d356762bac002d35675395d00000b5ba315d00000b5beb15d00000b5b62a8c002d35673b3ac002d3567
noncomputable def c1930trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x5395dcee7966f01d9dcee7966fa315dcee7966feb154cee7966f53954cee7966feb15dcee7966f01d9d05a7966feb15d05a7966f5395d05a7966f5395405a7966fa315405a7966feb15405a7966fa315d05a7966fa3154cee7966f
noncomputable def c1930trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1039376154309991) c1930trrl c1930trrr
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1470407823592283) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1818088462072310) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xdcf3bb4f3bcee7905a79000169e773002d3dcf31b4f319e6230000300000), (unpackWindows 21 4 5 0x1d9d5395deb15da315d53954eb154a31543b14e3b3ac72bac62bac72a8c62a8c000ec629ca6758a5758a5518a01d8a0000700000), c1930t⟩
theorem c1930tlll_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tlll.values = true := by
  decide +kernel
theorem c1930tllr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tllr.values = true := by
  decide +kernel
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30067735728) c1930tlll c1930tllr (by decide +kernel) c1930tlll_closed c1930tllr_closed
theorem c1930tlrl_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tlrl.values = true := by
  decide +kernel
theorem c1930tlrr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tlrr.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1497031066762962) c1930tlrl c1930tlrr (by decide +kernel) c1930tlrl_closed c1930tlrr_closed
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1470411294875057) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trll_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trll.values = true := by
  decide +kernel
theorem c1930trlr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trlr.values = true := by
  decide +kernel
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32482013976391) c1930trll c1930trlr (by decide +kernel) c1930trll_closed c1930trlr_closed
theorem c1930trrl_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trrl.values = true := by
  decide +kernel
theorem c1930trrr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trrr.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1039376154309991) c1930trrl c1930trrr (by decide +kernel) c1930trrl_closed c1930trrr_closed
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1470407823592283) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1818088462072310) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 5685591217
noncomputable def c1931tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dd9dcf2a00766773ca855199dcf2a15d66773ca855180b4f2a15d602d3ca800000000600000677318001d80b4f2a007702d3ca8
noncomputable def c1931tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ee79db172a969e76c58aeda79db172bb69e76c4003da79db10000000ca040006e63281000169e62758aa5a79db1
noncomputable def c1931tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 942488752) c1931tlll c1931tllr
noncomputable def c1931tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f3b99e00000194e080004c6538200013cc4e08003da79db972a9b9e76c58aeee79db172bbb9e76c4003ee79db9
noncomputable def c1931tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec500169f6a3153cefb4bac54f3bed23b953cefb48ee50016ed23b14005bb4a8c50016ed2eb14005bb48ec54f3bed2
noncomputable def c1931tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675420330) c1931tlrl c1931tlrr
noncomputable def c1931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695017311665) c1931tll c1931tlr
noncomputable def c1931trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d99dcd43cee54f3b9f63b14000100c076000050f3b153cee7da8c54f3b9f6eb14005a7d8ee500169f601d8005a7dbac54f3b9f6
noncomputable def c1931trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28c54f3ba4feb14005a93cee50016a4f3b153cee93c003ee79747000fb98d85cece8000b23000f69e5d1e8c50016a4f
noncomputable def c1931trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537943) c1931trll c1931trlr
noncomputable def c1931trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1546677356755180b4d59d5d602d356701dc0b4d59d8ae8000b5b3b953cee93d8aa0000b5b72a80002d6dcae8000b5b
noncomputable def c1931trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1caeee7966f62a9b9e59bdcaa6e7966f62bbb9e59bd8aeda7966f01dd9dcd59d8aa5a7966f72a969e59bdcaeda7966f
noncomputable def c1931trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500662674791) c1931trrl c1931trrr
noncomputable def c1931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4038694517327) c1931trl c1931trr
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801660946934) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4f3bdcf369e400b677305a7b98c0018000), (unpackWindows 14 3 5 0x1caeb15d72a8c5500772bac551803b0ee5758aa31476280038000), c1931t⟩
theorem c1931tlll_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlll.values = true := by
  decide +kernel
theorem c1931tllr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tllr.values = true := by
  decide +kernel
theorem c1931tll_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 942488752) c1931tlll c1931tllr (by decide +kernel) c1931tlll_closed c1931tllr_closed
theorem c1931tlrl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlrl.values = true := by
  decide +kernel
theorem c1931tlrr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlrr.values = true := by
  decide +kernel
theorem c1931tlr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675420330) c1931tlrl c1931tlrr (by decide +kernel) c1931tlrl_closed c1931tlrr_closed
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695017311665) c1931tll c1931tlr (by decide +kernel) c1931tll_closed c1931tlr_closed
theorem c1931trll_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trll.values = true := by
  decide +kernel
theorem c1931trlr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trlr.values = true := by
  decide +kernel
theorem c1931trl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537943) c1931trll c1931trlr (by decide +kernel) c1931trll_closed c1931trlr_closed
theorem c1931trrl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trrl.values = true := by
  decide +kernel
theorem c1931trrr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trrr.values = true := by
  decide +kernel
theorem c1931trr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500662674791) c1931trrl c1931trrr (by decide +kernel) c1931trrl_closed c1931trrr_closed
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4038694517327) c1931trl c1931trr (by decide +kernel) c1931trl_closed c1931trr_closed
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801660946934) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 5685599217
noncomputable def c1932tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d97cc6ea00763e91ba85498fa46ea15b63e91ba801d80a46ea15260291ba8000000006000003e9118000017cc46015b60291ba8
noncomputable def c1932tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18add237cb1000148dde74003d237cb162a548df2c4000522328156d97cc6ea00038291bb00000000ca040006623281
noncomputable def c1932tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453409377192) c1932tlll c1932tllr
noncomputable def c1932tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9314005372800046f989e01d800236a8ec50014dca00011194e080005de838262a598df2c58ade637cb100000194e080005df489e
noncomputable def c1932tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c500148eedb151be7728ec500148ee931400523b8ec546f9dca3b1577d372a4c55df4dcadb1577d372a4c546f9dca
noncomputable def c1932tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763733614026) c1932tlrl c1932tlrr
noncomputable def c1932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046707377) c1932tll c1932tlr
noncomputable def c1932trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d80a4543cec5000040300011bbd00c076000050f3b151be63ba4c546f98ee3b1577d23ba4c55df48eedb1577d23bb6c546f98ee
noncomputable def c1932trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c50014947000f1bbe88cec500149479314005251c003e62361701d97cc543c0038003617000f488d85cecd8000a23
noncomputable def c1932trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31740990735) c1932trll c1932trlr
noncomputable def c1932trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18adc6efa5362a4000294d8ad8000a5362a51bbe94e4c546f9947931577d251f6c55df49473b151be651f6c546f9947
noncomputable def c1932trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ade63766762a548dd99d8add23766762a598dd99d5265f3155f56d80a4557d5263e9155f56d8fa4557d5b65f3155f
noncomputable def c1932trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453312251231) c1932trrl c1932trrr
noncomputable def c1932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015052978503) c1932trl c1932trr
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675468014) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46f9cc6f48deefa0014be62fa44148c6efcc47488c0018000), (unpackWindows 10 3 5 0x18adb15256d8a9300766d8a931476280038000), c1932t⟩
theorem c1932tlll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlll.values = true := by
  decide +kernel
theorem c1932tllr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tllr.values = true := by
  decide +kernel
theorem c1932tll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453409377192) c1932tlll c1932tllr (by decide +kernel) c1932tlll_closed c1932tllr_closed
theorem c1932tlrl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlrl.values = true := by
  decide +kernel
theorem c1932tlrr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlrr.values = true := by
  decide +kernel
theorem c1932tlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763733614026) c1932tlrl c1932tlrr (by decide +kernel) c1932tlrl_closed c1932tlrr_closed
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046707377) c1932tll c1932tlr (by decide +kernel) c1932tll_closed c1932tlr_closed
theorem c1932trll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trll.values = true := by
  decide +kernel
theorem c1932trlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trlr.values = true := by
  decide +kernel
theorem c1932trl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31740990735) c1932trll c1932trlr (by decide +kernel) c1932trll_closed c1932trlr_closed
theorem c1932trrl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trrl.values = true := by
  decide +kernel
theorem c1932trrr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trrr.values = true := by
  decide +kernel
theorem c1932trr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453312251231) c1932trrl c1932trrr (by decide +kernel) c1932trrl_closed c1932trrr_closed
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015052978503) c1932trl c1932trr (by decide +kernel) c1932trl_closed c1932trr_closed
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675468014) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 5688647217
noncomputable def c1933tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b2e093eac60c8024fab1bb20093eac4003824fab10000000060000000032810000fabca04ec8024fab1
noncomputable def c1933tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb2efabeac4ecbbeafab1832efabeac60c83eafab1bb2e093eac4003beafab13b20fabeac6ec83eafab1
noncomputable def c1933tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253652294321) c1933tlll c1933tllr
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1d927d5f7990600127de65d80049f7997655f5bc201d957d6f0990655f5bc201d80049f7990649f5bc265d8004af0807649f5bc201d80022ea800055e5382000127d5e7800055f579e6418004af0997649f5bc2
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x641957d60fd97649f583f01d957d60fc07649f583f6418004a0fd976001283f641927d60fc003beaf61701d8000143c003800361765d957d5f7997649f57de01d957d5f7990655f57de3b14000100cecb8000923
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb2efabd95cecbbeaf657832efabd95e0c83eaf657bb2e093d95cec83eaf657bb20fabd95cecb824f6578320093d95eec8024f657bb2e000252e0c8000094bbb20000252e0cb800094b3b20093d95e0cb824f657
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749752436799) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719675082718) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x157d64fa80127d5e093c0018000), (unpackWindows 11 3 5 0x1765e0cb9d97bb210640ec832ec641803b00038000), c1933t⟩
theorem c1933tlll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlll.values = true := by
  decide +kernel
theorem c1933tllr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tllr.values = true := by
  decide +kernel
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253652294321) c1933tlll c1933tllr (by decide +kernel) c1933tlll_closed c1933tllr_closed
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749752436799) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719675082718) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 5826255237
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8033c3370f1033400c00c0c3003c43f2
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 5826255257
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80cdc3340f200c40f100c0c3000330f1
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033cfc8ff2ffcb033
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 5826255277
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd003300c00c0c30f0c00f1
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf3fcbff200c83f2cfc8033
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 5826255337
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2f03c400cdc033400f1c03c43030000c3003000030c0f1
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff003c30cfcc33ff3f2c00cf33f2f0fc833f23cfc8c00f
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 5826255357
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf203370cd03cb03103c400c00c0c3000c70f1
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fffc80330fcb3f23fcb033
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 5826255377
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd333700c03c7c3000c0c3000330f1
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33c03cff2ffc83f230cbc32cfc8033
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 5826255477
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd00f303c00c0c30f0c00f1
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf3fcbff230c83f2cfc8033
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 5826255537
noncomputable def c1941tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f1003c700f100fc700f0000c03030003c0003c
noncomputable def c1941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc8c3f2f0fc803f2f0fc400cdc033703f2
noncomputable def c1941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1941tll c1941tlr
noncomputable def c1941trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ffffc80033c00cf3ff233fcbcff20ffc8fff2
noncomputable def c1941trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c1941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c1941trl c1941trr
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1941t⟩
theorem c1941tll_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tll.values = true := by
  decide +kernel
theorem c1941tlr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tlr.values = true := by
  decide +kernel
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1941tll c1941tlr (by decide +kernel) c1941tll_closed c1941tlr_closed
theorem c1941trl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trl.values = true := by
  decide +kernel
theorem c1941trr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trr.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c1941trl c1941trr (by decide +kernel) c1941trl_closed c1941trr_closed
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 5826255557
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8033c3370f1033403c00c0c3003c43f2
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 5826255577
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203370cd03c80f100c0c3000f30f1
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033cfc8ff2ffcb033
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 5826263217
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80cdc3340f203c70f100c0c3000c400d
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033cfc8ff2ffcb033
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 5829471217
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf0038ff2ffc80330fc80cdc3340f100c0c30c3c73f2
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 5832671217
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd03cb0f203c70f100c0c3000c40cd
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c0333fcbff2003b033
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 5835871217
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf003b00ecfc8ff2ffc8033
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 5839071217
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf0038ff2ffc80330fc80cdc3340f100c0c30c3c73f2
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 5845471217
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc8c3f20033700cd00fcb00f1303c43030000c30030003c7c0f1
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff003c30cfcc33c000ec00ccf3f20cfcb33f2fcfc8c00f
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 5848671217
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c3340f2c3c80f1c3c403100c0c30c0c40cd
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0f0038033cfc8ff2ffcb033
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 5851871217
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323337ccd00cb0f10337c3000c0c3003c70cd
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33c03c00ec038ff20fcb3f2ffc8033
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 5855071217
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033ffc800ec0cf3f2c3343f2c3c403030c00f10334ff2
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 5861471217
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00f8ff2ffc80330fc80cdc3340f100c0c30c3c73f2
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 5864671217
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33703203370cd33340f1c3c7c3000c0c3030c4c0d
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33c03f03e03fbff2cfc8ff200fb0fe
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 5867871217
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf00fb03ecfc8ff2ffc8033
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 5871071217
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cf00f333f03e3fcbff200f8033
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 5877471217
noncomputable def c1957tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1c03c403f1c0fc700f0000c03030003c000f1
noncomputable def c1957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcbc3f203fcb03f20033700cd00fc8c3f2
noncomputable def c1957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1957tll c1957tlr
noncomputable def c1957trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f000f80033c00ccfff2f3fc83ff2cffcbfff2
noncomputable def c1957trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c1957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c1957trl c1957trr
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1957t⟩
theorem c1957tll_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tll.values = true := by
  decide +kernel
theorem c1957tlr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tlr.values = true := by
  decide +kernel
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1957tll c1957tlr (by decide +kernel) c1957tll_closed c1957tlr_closed
theorem c1957trl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trl.values = true := by
  decide +kernel
theorem c1957trr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trr.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c1957trl c1957trr (by decide +kernel) c1957trl_closed c1957trr_closed
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 5880671217
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00f8ff2ffc80330fc80cdc3340f100c0c30c3c73f2
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 5883871217
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3340f2c3cb0f100c0c3003c40cd
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c0333fcbff200fb033
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 5826279217
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00ccff2ffc800f0fc80cdc3340f100c0c30c3c73f2
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 5826303397
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c331f0cc40331000c03030cc0330331
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cbccf20f3cb0cf20033700cd033c8ccf2
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1961tll c1961tlr
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33ff30f0c33f330ff003c330f3cc3fc0f3c00ccc0f330fcbfcf200fcb03f2f0fc8c00f
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 5826303597
noncomputable def c1962tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f130cc7c331003c40331000c03030cc0f30331
noncomputable def c1962tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c83cf2cf3c8ccf2c03340cf2c33cbccf2
noncomputable def c1962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1962tll c1962tlr
noncomputable def c1962trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fc00ccc0f3f03cfc3f200fcb03f230fc80033
noncomputable def c1962trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33fc0cf0c33ff30f0cc3f330f3cc3cc0cf
noncomputable def c1962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c1962trl c1962trr
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1962t⟩
theorem c1962tll_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tll.values = true := by
  decide +kernel
theorem c1962tlr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tlr.values = true := by
  decide +kernel
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1962tll c1962tlr (by decide +kernel) c1962tll_closed c1962tlr_closed
theorem c1962trl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962trl.values = true := by
  decide +kernel
theorem c1962trr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962trr.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c1962trl c1962trr (by decide +kernel) c1962trl_closed c1962trr_closed
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 5826311257
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233cb332c3343323cc80f1c3c7c0c00c0c30c0c40cd
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3cf00ff03c033c0ccff20fcb3f2ffc8cf3
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 5826311297
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb0cd0ccb33203c70f100c0c30f0300cd
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3c03cccf00cf033cfc8ff2ffc8cf3
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 5826311337
noncomputable def c1965tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1ca6967d2074a100029a544a154a28a28f1285558a28a3c4a155a58a28f0000058a6961c4a154000a28f0000029a583000000000000c012309000003004a15400002831285500a28a3c
noncomputable def c1965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d200a6968400748a29a5a11231158a28f6848c45a58a3da001d529a58a7c48c44000a3da1231100a28f681d284a28a695074a158a29a540001da58a6951231128a28f68
noncomputable def c1965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128234849213012) c1965tll c1965tlr
noncomputable def c1965trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x748a3dc84c8748c000009030000160c51c08000059f607020074800dc84c8748c28a3dc451d231628f7114748c0000dc2500001a583140400006967d81d1d230028f7114000000314702
noncomputable def c1965trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x74a128a3d5731d285628f55cc00076967d5631d284000355cc74a100a3d5731d230029a456c748c28a6915b00748a696303c00070000d2170001da583485c748c58a6915b
noncomputable def c1965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2001454763023) c1965trl c1965trr
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x6967d629a28a68029a29a59628f28a3c028f69629628a28a28028a00029a5830000c0000), (unpackWindows 5 3 6 0x74a100748748c0001c0000), c1965t⟩
theorem c1965tll_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tll.values = true := by
  decide +kernel
theorem c1965tlr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tlr.values = true := by
  decide +kernel
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128234849213012) c1965tll c1965tlr (by decide +kernel) c1965tll_closed c1965tlr_closed
theorem c1965trl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965trl.values = true := by
  decide +kernel
theorem c1965trr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965trr.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2001454763023) c1965trl c1965trr (by decide +kernel) c1965trl_closed c1965trr_closed
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 5826311397
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc83f20ccb3323ccb0f10337c0c00c0c3003c70cd
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fc0cccf33fcbff200cfcf3
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
