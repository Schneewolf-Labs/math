import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c129M : Machine 4 := unpackMachine4 1528701217
noncomputable def c129tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18b600e872daad803a1cb400280e872d00007439054000390e4152ad803a1cb400000e828100008720a058b9000018000000000600ab900001800000000ca040000007415
noncomputable def c129tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62ea08a1cb6aba822872d62d808a1cb6ab6022872d2aea08a1cb58baa1c872daaea8721cb6ab621c872d2ad88721cb58b621c872d2aea8721cb4ab6022872d
noncomputable def c129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706512685) c129tlll c129tllr
noncomputable def c129tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16c58003bc90156e4391557558011ab15d57143aac56c58011ab10156000ef25755b90eab10157143aac4055b90eab15b16743aac57559d0eab15b16e43aac56c5c50eab1
noncomputable def c129tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62ee0000e398b6000089e5b16001d174002800038e2aee0000e396c580114555d5600451556c5c50e4555d56e439154055c50e4555d571439154055800745d
noncomputable def c129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1564904318037) c129tlrl c129tlrr
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22981700273) c129tll c129tlr
noncomputable def c129trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18b6450e5a22ad80045688002c50e5a22ad8e4396898b6390e5a22ad91439688ab61d0e5a262d874396898b600075a2000a001d688ab600075a2000a7439688002b90e5a2
noncomputable def c129trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62d808a16eaab602285ba2aea87216e98baa1c85baaaea87216eaaba80e85ba62d887216e8aba80e85ba62d803a16eaab600e85ba62ea03a16eaab621c85ba
noncomputable def c129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698122765730) c129trll c129trlr
noncomputable def c129trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b16743988d7559d0e6235b16000247d6c580076235d56001d88d8ba80008c6aaea00023198b600008c662ea08a16eaaba82285baaad80002318055800091f
noncomputable def c129trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b1608a18ed6c58000947015687218ed6c5a1c863b015608a18ed7558011623015603a18ed755c50e6235d56e43988d6c5c50e6235b16004588d6c580e863b
noncomputable def c129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1564904318499) c129trrl c129trrr
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737260242362) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935073278110) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x118a1ce438e870228439003a00038000), (unpackWindows 11 3 5 0x155d58ba9575aad8c5b0ab62eab5b1602ac0028000), c129t⟩
theorem c129tlll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlll.values = true := by
  decide +kernel
theorem c129tllr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tllr.values = true := by
  decide +kernel
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706512685) c129tlll c129tllr (by decide +kernel) c129tlll_closed c129tllr_closed
theorem c129tlrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrl.values = true := by
  decide +kernel
theorem c129tlrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrr.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1564904318037) c129tlrl c129tlrr (by decide +kernel) c129tlrl_closed c129tlrr_closed
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22981700273) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trll.values = true := by
  decide +kernel
theorem c129trlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trlr.values = true := by
  decide +kernel
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698122765730) c129trll c129trlr (by decide +kernel) c129trll_closed c129trlr_closed
theorem c129trrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrl.values = true := by
  decide +kernel
theorem c129trrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrr.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1564904318499) c129trrl c129trrr (by decide +kernel) c129trrl_closed c129trrr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737260242362) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935073278110) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1592701217
noncomputable def c130tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x390e415000a03a1cb400021c82810000001d0540001d0e41563200000600000000328100000000600ab800001809ae0000060000000e8281
noncomputable def c130tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b600e89b15b1803a26c56c9a1c872d63268721cb4ab600e89b1000a8721cb4ab9a1c872d9ae603a1cb56c980e872d632603a1cb66b9a1c872d
noncomputable def c130tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736990496557) c130tlll c130tllr
noncomputable def c130tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19358003ac15b18000eb058c621c89b10156000eb057358003ac12ad887226c66b621c89b1015687226c5735a1c89b164d687226c56c621c89b1
noncomputable def c130tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1935b90e44d2ad8e4391358c61d0e44d0156e439135735b90e44d2ad874391366b61d0e44d015674391357359d0e44d64d674391356c61d0e44d
noncomputable def c130tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702417676993) c130tlrl c130tlrr
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702418614705) c130tll c130tlr
noncomputable def c130trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26ba800038e632a0000e398c60007455000a0000e38aba800038e5cd6001d15593580074555b18e4391358c6390e44d0156001d1556c60007455
noncomputable def c130trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b9b90e5a25b26e4396898c99d0e5a2000ae439688ab9b90e5a22ae6743968a6b99d0e5a25b26001d6898c980075a2000a74396896c99d0e5a2
noncomputable def c130trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671118754) c130trll c130trlr
noncomputable def c130trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18c61d0e6232ad8e43988d8c600076232ad8743988e6b61d0e6236318000207cab600076230156000207d935800081f5b18000207e6b60007623
noncomputable def c130trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16c621c863b631887218ec055a1c863b5cd687218ed935a1c863b64d603a18ed6c600e863b6318e43988c05580e863b5cd603a18ed8c600e863b
noncomputable def c130trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660255196707) c130trrl c130trrr
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1703417013666) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660255196237) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1c871d0e439003a00038000), (unpackWindows 13 3 5 0x31935b2735ccab9b18c5b1935b0ab6326b5cd602ac0028000), c130t⟩
theorem c130tlll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlll.values = true := by
  decide +kernel
theorem c130tllr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tllr.values = true := by
  decide +kernel
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736990496557) c130tlll c130tllr (by decide +kernel) c130tlll_closed c130tllr_closed
theorem c130tlrl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlrl.values = true := by
  decide +kernel
theorem c130tlrr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlrr.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702417676993) c130tlrl c130tlrr (by decide +kernel) c130tlrl_closed c130tlrr_closed
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702418614705) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trll.values = true := by
  decide +kernel
theorem c130trlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trlr.values = true := by
  decide +kernel
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671118754) c130trll c130trlr (by decide +kernel) c130trll_closed c130trlr_closed
theorem c130trrl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trrl.values = true := by
  decide +kernel
theorem c130trrr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trrr.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660255196707) c130trrl c130trrr (by decide +kernel) c130trrl_closed c130trrr_closed
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1703417013666) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660255196237) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1784701217
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc400f1f0fc3cff0000c7cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd3c3343c0d0cc343f0d00034300d3f3c4f3f13ffc40c0d
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccfbff3efc0f83c3eff0f830f20f3c830323cf34ffcd0f0c8303e
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3cff033c03cfc0f3c00cfc03ff3fbf3feffff8f303
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1848701217
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc7ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccd3cf343f0d00334f0cd3ffc40c0d3c3c4fcf13cfc4330d
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3efc3f83c3eff0fbf33e0f3c8303e0c0c83c320c3cbf03e
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3cf00f3f03cf30f3f00cf303fcffbfffe3c00cff03
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1912701217
noncomputable def c133tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c3c33033cc3cf30330c3cc30000c0c030f00c0c330
noncomputable def c133tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x331f3fc00031030c7c3f0333c3ccf030fc0cff0
noncomputable def c133tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246000) c133tlll c133tllr
noncomputable def c133tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc343ff13ffc40c0d3f3c433f10c3c4f0f10f3c4f3f1
noncomputable def c133tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd0f334fccd0cf3430cd03c343f0d00334f0cd
noncomputable def c133tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c133tlrl c133tlrr
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c133tll c133tlr
noncomputable def c133trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f83cf20c0f8f03e0ccc83f323ff3430320f0c830f2
noncomputable def c133trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfeffcf8f0fefc3fbf33e3f0fbfc3e3ccf8ff3e
noncomputable def c133trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c133trll c133trlr
noncomputable def c133trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30cf3033fc0cf0c3ffff8f0033cffbf3fe3fff8fc03
noncomputable def c133trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0cc3cf30f0fc3c3c0f3ff0c300f3c03cfc0f
noncomputable def c133trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c133trrl c133trrr
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c133t⟩
theorem c133tlll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlll.values = true := by
  decide +kernel
theorem c133tllr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tllr.values = true := by
  decide +kernel
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246000) c133tlll c133tllr (by decide +kernel) c133tlll_closed c133tllr_closed
theorem c133tlrl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlrl.values = true := by
  decide +kernel
theorem c133tlrr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlrr.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c133tlrl c133tlrr (by decide +kernel) c133tlrl_closed c133tlrr_closed
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trll.values = true := by
  decide +kernel
theorem c133trlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trlr.values = true := by
  decide +kernel
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c133trll c133trlr (by decide +kernel) c133trll_closed c133trlr_closed
theorem c133trrl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trrl.values = true := by
  decide +kernel
theorem c133trrr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trrr.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c133trrl c133trrr (by decide +kernel) c133trrl_closed c133trrr_closed
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 2040701217
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf0ff3c3c0f0f3cc3ff30fc3c3fc30f0cc3f030000c3c030f30c3f330
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330d0fc34fff13f3c4f3f1030340331003c7fff0fcfc3cff0000c4f0f1
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3efccfbf03e0f3c8303e0f0f830320f0c8f3cd3c334fccd3ff3430f2
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3cff0f3fcccf00f3f03cf0333f0cff3fefc3fbfcfeffff8f333
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 2104701217
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b5e74410b56d79d1042d2b5e001d6840001d1041500008b410556d780075a100016820a0400000e828100008820a056da000018000000000600ada00001800000000ca040000007415
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7adb6822cf40568268b3d7ada8822cf5af5cd16835015a8822cf4056da08b3d6bd7045a0d5af580e8835000b045a0d56d7801342d5b5e8b410b4ad7801342d000a03a20d4002cd16835
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745079112749) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5b720000e39af5800099e000a0000e3805680074657ada001d194adc800038e2b5e09a1764ad7da085d95b5f6821764ad7a2085d9015a000f345eb68003cd15b5e88217656d782685d9
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1eb6cd167c37ada000293deb6c1167c37ada03a1f0c056c1167c3015b3459f0daf580136a2015a000287c002a2d06a2000a7441a89af59d106a26bd68b41a8805680e87c3
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671119010) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110576298813) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1345a08b001345a074401345a08441003a00038000), (unpackWindows 7 3 5 0xb6bcad7bd6d015ad7ac0028000), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745079112749) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671119010) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110576298813) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 2168701217
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3a4e415000a03a1cb400049c82810000001d0540001d0e4150000000ca0400000e828100000000600ab800001806ae0000060000021c8281
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55ba4e9355b56e93a4d5ab6c9d272d0156743a4d56d59d0e9356ada8749cb4002c9d272d6ada03a1cb4002a1d272d2ada8749cb4ab6c9d272d
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736185190189) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29d0e5a2000ae93968800280075a22ada001d689ab680075a2000a0000e38aba800038e5b56000eb0405580074555b56001d155aba800038e
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55c9d26bb5b572749aed6d580e86bb01568749aed6d5a1d26bb0156000207d6d5800081f6ada7439728ab6ba4e5ca6adae93972805580e86bb
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736214705610) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951246529) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127490e93a4e3a1c03a00038000), (unpackWindows 6 3 5 0x1ab6956d5b5602ac0028000), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736185190189) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736214705610) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951246529) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 2232701217
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb2949cb4ab680e8935000a03a1cb40001d0e41500012939054002a25272d00012720a0400000e828100008720a05ad8000018000000000600ab800001800000000ca040000007415
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5b294a4d40558003ac12adb294a4d5ad6a2529350157294a4d56d6ca529352ada894a4d5ad69d129350156894a4d4ab69d129356b5a03a24d40559d129355b5a744a4d56d6a252935
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569408846133) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5a000207cab680076a30156000207c0029d0e5a2000b29396896d6800081f6b6a0000e38002800038e2aea0000e396d680074556b5a000eb0405580074556b5a001d15400280075a2
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5b5b2949b2dad6ca526cb6b5a8949b2cab6a2526cb5b5a8949b2cab6ca526cb5b5a7449b2dad680e86cb2ada7449b2c055ca526bb015603a1aec055a2526bb5b5a03a1b2dad69d126cb
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844285830819) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569407908545) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94a48948e894a4e3a1c03a00038000), (unpackWindows 6 3 5 0x1ad6adad2ada02ac0028000), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569408846133) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844285830819) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569407908545) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 2424701217
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0f1030c7cff0000c40331f33c3cf30f03c3cc30000c3c030f0cc3c3f0
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf34f3cd0f33430cd3c334fccd0fc34330d03c340c0d3cfc4fff100c3400cd
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcfbf0feff0fbf03e0f0fbf33e0f3c83f320c3c83c323ff3430320ccc8303e
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3cff0f3c03cf3f33ffccfc0f3c3ccf3333fcccf033fcffbfffe3f0ccfcf3
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2680701217
noncomputable def c139tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdc6545adec0b192d6b7b0dc64b5adec0b19516b7b0dc64002dec0b19016b7b000000000600a7400001802c64002dec3719016b7b0
noncomputable def c139tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328c2812c6c0000a040000003281000005b0a04b1951947b0dc64ca2dec0b192d947b0dc64b651ec371951947b0
noncomputable def c139tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762678130608) c139tlll c139tllr
noncomputable def c139tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaca32914b1dad6ca45000b45b2914b1dd16ca458d8a05b2876c538003ca10000b651854b1b2d9461500014651854002ad6ca45
noncomputable def c139tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c53800b6650162ca3f3263b8b28fcc90162ca33764058d16fcc98ee205bf324058ad6fcc98ee2b5bf3263b8d16fcc9
noncomputable def c139tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23758044361) c139tlrl c139tlrr
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46613) c139tll c139tlr
noncomputable def c139trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000163a3b8b28b6650162b6519b63628000382016345ad9963b8d16b6658ee205ad994058ad6b6658ee2b5ad994058b28b665
noncomputable def c139trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x371c816b5be2c72002d6fb71c800b5be2c7205ad6f8002d1948b2000a002e2c8002ad948b22c76b6522c8b1dd1948b2
noncomputable def c139trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720614983054) c139trll c139trlr
noncomputable def c139trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x371cd1945be2c72b6516fb71cad945be2c7346516f8b1cb28b5bedc72b5ad6f8b1cd16b5bedc7345ad6fb71cb28b5be
noncomputable def c139trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23b8b28c953016345b254e3b8d16c9530162ca3254c058ad6c95301620002cbc058816c9538ee205b254e3b8ad6c953
noncomputable def c139trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3046071337987) c139trrl c139trrr
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763612280254) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23758026341) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa328b651946516c5ad805b1945d16b5ad605ac0058000), (unpackWindows 8 3 5 0x2c7658da3b880b1b14f1b140028000), c139t⟩
theorem c139tlll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlll.values = true := by
  decide +kernel
theorem c139tllr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tllr.values = true := by
  decide +kernel
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762678130608) c139tlll c139tllr (by decide +kernel) c139tlll_closed c139tllr_closed
theorem c139tlrl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlrl.values = true := by
  decide +kernel
theorem c139tlrr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlrr.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23758044361) c139tlrl c139tlrr (by decide +kernel) c139tlrl_closed c139tlrr_closed
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46613) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trll.values = true := by
  decide +kernel
theorem c139trlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trlr.values = true := by
  decide +kernel
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720614983054) c139trll c139trlr (by decide +kernel) c139trll_closed c139trlr_closed
theorem c139trrl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trrl.values = true := by
  decide +kernel
theorem c139trrr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trrr.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3046071337987) c139trrl c139trrr (by decide +kernel) c139trrl_closed c139trrr_closed
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763612280254) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23758026341) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 3320701217
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb19e28f7e02c6747bdf83719d1ef7e02c66f7bdf80b198def7e0dc6637bdf83719bdef7e02c6601bdf80b1980037e0dc66000df80b198f147b000000000600a7480001802c66fc51ec3719806f7e0
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bdf8a45000a37e2914b1d8df8a45b14e000f0940003f146158d8a01e2874002e28ca4500014651854000628c2810000002d854000016c2812c6c0000a0400000032810000ca30a04b1b0f14615
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3786519672800) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800b8b28d8a0000e08002800058e01638a337663b8d1efc4d01638a3f134058bf1466d8ee2f7bf1363b88defc4d0162f7bf1363b8806fc4d000b47e2914058806fc4d016237bf134058d1efc4d
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23b8d1f89d38ee2f7e274c058d1f89d38ee237e274e3b880789d3016237e274c058bdf89d301638a3274ec53800048301620002cbc002bf148b2000a3c522c8b1d8f148b22c76fc522c805880789d3
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 756631730) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763898071621) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa3f0f7e06fc00787e283c528ca628fa3def7bc6f7806fc518002c0018000), (unpackWindows 8 3 5 0x2c7658da3b880b1b14f1b140028000), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3786519672800) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 756631730) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763898071621) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 5240701217
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0ff3cb0cd33c8c3ec3c7f3103c733100c03313cc40cd
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 5880701217
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f30fb03333c80cdc337cf203c4f31fcc433100c0c30ccc70f1
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 7736701337
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0334cf230f833100c000c30300f1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 7736701377
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c803e30f80f100c0c0c0cc40cd
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 7736701397
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c8c3e003c0f100c0c0c0cc40cd
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 7736701537
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc40cd3cf00fc00c03f030f0331
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe3fc8c3e3cf8ffe
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 7736701557
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf230f80f100c0c3c0cc40cd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 7736701577
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20fc40cd0f3433100c0c3c3cf00f1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe30f8f3e03f8ffe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 7736701597
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf30f8f3ef03c0f10334c3c00c03300cc4cf2
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 9080701217
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc400f1f0fc3cff0000c7cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd3c3343c0d0cc343f0d00034300d3f3c4f3f13ffc40c0d
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccfbff3efc0f83c3eff0f830f20f3c830323cf34ffcd0f0c8303e
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3cff033c03cfc0f3c00cfc03ff3fbf3feffff8f303
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 9720701217
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc343c0d0cc34300d00cc400f1000340c0d
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e0f0c830f20f3c8ffcd3c334fccd3cf343032
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3cfc0f3cc3cff333c0ccfc333ccccf00f
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 10296701217
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f33c8c3e03c40300cc40cd
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 11640701217
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0334cf200c033103c4c3e
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 11960701217
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0334cf200c033103c4c3e
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 12280701217
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e00cc00f03c40cd00c0c300cc4cf2
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 12600701217
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83cd33c8ff203c43f100c00f00cc40cd
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f33f8ffe00cfc0f
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14200701217
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf0ff3c3c0f0f3cc3ff30fc3c3fc30f0cc3f030000c3c030f30c3f330
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330d0fc34fff13f3c4f3f1030340331003c7fff0fcfc3cff0000c4f0f1
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3efccfbf03e0f3c8303e0f0f830320f0c8f3cd3c334fccd3ff3430f2
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfcff3f3fc0cf03f3f0fcf0033f00ff3fefc3fbfcfeffff8f303
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 14264701217
noncomputable def c158tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd815000188620540007b10281000006c0a0400043102819d6c0001434a740000281ed500000a04b5d8000180000000006027578000180ed7600006000000003281
noncomputable def c158tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x275b621884ded6d8862137b5b000d84d2d6c003613675b000d84d2d6d8862134b5b0fd89c19d6c3f6270675b62189c1b4ea000fcf4b5b62189c1ed6d8862707b5b0fd89c1
noncomputable def c158tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16615445) c158tlll c158tllr
noncomputable def c158tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b5efb10c55000a01fb154b5efb10c55000bec43156b69fb10c559d7bec43154b5ec310c559d7b0c43154002c310c559d6c3f62137b5b0fd884dada70c43157b5ec310c55
noncomputable def c158tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16bec43b66d3afb10ed9016b0c43b66d3ac310ed9af6b0c43b6405a81b0ed9b4ea06c3b67b5e807ec552d7a01fb15675e807ec55b4ea002bb66bda81b0ed9
noncomputable def c158tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2983257959509) c158tlrl c158tlrr
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780358486093) c158tll c158tlr
noncomputable def c158trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb5b00039f99d6c000e7e6d3a8fd8875af6b88621d405a8fd8875af6a3f621d6bda8003f6d016b88621d675b007e9e19d6d0c4278675b7b109e1016a000fdb6d3ae218875
noncomputable def c158trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb5ee218ac29d7b8862b08002e218ac29d7a0036b0bb5e800dac2ada78862b0a75e8000aaa000a0036b08002800068e3a0a0000e0aa828000382ada60001a38b5e800dac2
noncomputable def c158trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4078876768761) c158trll c158trlr
noncomputable def c158trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d3a800078f016a00036dd0538000403ada601fab8ab698003afaaf6a000100fb5e8fd8ac2ada70c42b88b5e8fd8ac2000a3f62b0ab698fd8ac29d7a3f62b0ab69fb10ae2
noncomputable def c158trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaf6a01fad8ed3a8003b7baf6bec42d8c05a807eb63b4ea01fad8ebdac310b63016bec42d8c05ac310b63b4eb8862d0ed3a8fd8b43b4eb0c42d8ed3afb10b63
noncomputable def c158trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013590650295) c158trrl c158trrr
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079919139522) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013719690969) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xfc3f6310c7b10862000340018000), (unpackWindows 17 3 5 0x76bd9d7a5af7b5b4eb62d6d5ed6d3a80b5ada7daa0a7420a7aa0a74140028000), c158t⟩
theorem c158tlll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlll.values = true := by
  decide +kernel
theorem c158tllr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tllr.values = true := by
  decide +kernel
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16615445) c158tlll c158tllr (by decide +kernel) c158tlll_closed c158tllr_closed
theorem c158tlrl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlrl.values = true := by
  decide +kernel
theorem c158tlrr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlrr.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2983257959509) c158tlrl c158tlrr (by decide +kernel) c158tlrl_closed c158tlrr_closed
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780358486093) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trll.values = true := by
  decide +kernel
theorem c158trlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trlr.values = true := by
  decide +kernel
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4078876768761) c158trll c158trlr (by decide +kernel) c158trll_closed c158trlr_closed
theorem c158trrl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trrl.values = true := by
  decide +kernel
theorem c158trrr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trrr.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013590650295) c158trrl c158trrr (by decide +kernel) c158trrl_closed c158trrr_closed
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079919139522) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013719690969) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
