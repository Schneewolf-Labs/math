import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c850M : Machine 4 := unpackMachine4 3853892477
noncomputable def c850tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa2af6bda820aabdaf6a0000a0019a80002bdaf6a02a2af6bda8000299af40c000af6bd0300003daf1800000000060000019af180000a0001030002c9af40c
noncomputable def c850tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa2126beea20a849afba8aa20f6beea20a83dafba82a2126beea2a8a80126a082aa0049a820aac9af6a02a2b26bda82a8ac9af6a02a2a0049a80a883dafba8
noncomputable def c850tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748353184) c850tlll c850tllr
noncomputable def c850tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82ab26bd170a8a801245c82aaf6bd170a8ac9af45caa2b26bd1720aa99af45c2a2af6bd170a8a99af45caa20004aea20a80012ba8aa2a66bd172a8abdaf45c
noncomputable def c850tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x150535f7ac10150095eb0515435f7ac15550d7deb0510535f7ac100000335e5400035ed79582aa004917000000032810000d78ca0405435f7ac1
noncomputable def c850tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923396408412) c850tlrl c850tlrr
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723702066088) c850tll c850tlr
noncomputable def c850trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55500935f55105024d7d55414d7b5f54054024d7d545500935f5515435ed7d55550d7b5f555050257ac15550095eb051050257ac10150d7b5f5510535ed7d5
noncomputable def c850trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5550d7b60f910535ed83e541403360f805435ed83e4550d7b60f915400cd83e555003360f9505000091a01500000c09105000091a015003360f910500cd83e
noncomputable def c850trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444453603285) c850trll c850trlr
noncomputable def c850trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa2000194de0a8000653744140002529505000094a2a2000194dd505024d83e45500002529554024d83e015009360f9154024d83e441409360f9554000094a
noncomputable def c850trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a88001253782a000494dea8849af53782a126bd4dca880012537aa20f6bd4de0a83daf537aa2066bd4de0a819af5372a20f6bd4dca8849af537
noncomputable def c850trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723728921911) c850trrl c850trrr
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444507736126) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1190782139073) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12935ef6bccd7824d6bda03340030000), (unpackWindows 13 3 5 0x4155aa2a54560a855102a20a8291052aa8455002a00028000), c850t⟩
theorem c850tlll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlll.values = true := by
  decide +kernel
theorem c850tllr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tllr.values = true := by
  decide +kernel
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748353184) c850tlll c850tllr (by decide +kernel) c850tlll_closed c850tllr_closed
theorem c850tlrl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlrl.values = true := by
  decide +kernel
theorem c850tlrr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlrr.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923396408412) c850tlrl c850tlrr (by decide +kernel) c850tlrl_closed c850tlrr_closed
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723702066088) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trll.values = true := by
  decide +kernel
theorem c850trlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trlr.values = true := by
  decide +kernel
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444453603285) c850trll c850trlr (by decide +kernel) c850trll_closed c850trlr_closed
theorem c850trrl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trrl.values = true := by
  decide +kernel
theorem c850trrr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trrr.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723728921911) c850trrl c850trrr (by decide +kernel) c850trrl_closed c850trrr_closed
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444507736126) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1190782139073) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 7693892477
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4f00c00f3033cc3c0c003f0000c0c0300c0c0300c
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f00338c0ce0003cc00203fc400fd0c3f7c002
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 8973892477
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3310ff30c0310c0303ff0cffc033ccccfc003f00cfc33030000c03030cc3c00ff0
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fcfc033f03cf33f38c0ce30f3b000f33ff4c3fd03ff400fd003c40ff1303f4c002
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 10253892477
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cec003c0ff1003f4c0020c03033cc000c0303000fc000f1
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 14093892477
noncomputable def c854tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bd001e6f2000280066a0015001e6f20af40079bc8000a000103000299b140c000000006011258000180000066c46011258000a98
noncomputable def c854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd88ca04af782b945c7bde0ae517000000032812bde01e5171ef7807945c2bd00ae6f21ef402b9bc8015e01e517005782b945c
noncomputable def c854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22551436232) c854tll c854tlr
noncomputable def c854trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a24000f2b4af7d7377a17bdf5cdde84a890003cad7bde3cdde84002d7377a1000a3cdde840578f377a12bde3cdde84057d7377a1
noncomputable def c854trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a24000175def400159667a24000163ca8900065b72bd0000e599ef400039667a2400572b4054000030201500336518af40015966
noncomputable def c854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723970514093) c854trl c854trr
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 841877) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x57201e400a99b1019a00180018000), (unpackWindows 10 3 5 0x1e8915127bde57bc057bde82bd002a00028000), c854t⟩
theorem c854tll_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tll.values = true := by
  decide +kernel
theorem c854tlr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlr.values = true := by
  decide +kernel
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22551436232) c854tll c854tlr (by decide +kernel) c854tll_closed c854tlr_closed
theorem c854trl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trl.values = true := by
  decide +kernel
theorem c854trr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trr.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723970514093) c854trl c854trr (by decide +kernel) c854trl_closed c854trr_closed
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 841877) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 15373892477
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400035e32812a2001be8b2148006fa2ca4160000a04002800040c000a66bd0320b98000180000000006020b28000180000066bc60000280066a0
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2148000058f2a2000196dd10a000383ea428000e0f805400cd83e4416000df3690580037cda416000de5400000cd795441600026640540000302
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169707513749) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19af019a00180018000), (unpackWindows 9 3 5 0x521444290a40a88520b441602a00028000), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169707513749) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 16653892477
noncomputable def c856tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2af6bda80002c9af40c000a0019a80002bdaf6a0000a000103000299af40c0000000060000019af1800000f6bc600002bdaf40c
noncomputable def c856tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a8a80126a082eb26bda8216ac9af6a02a2a0049a80a8ac9af6a082eaf6bda8216abdaf6a0000b26bda82a8ac9af6a0
noncomputable def c856tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923461015200) c856tllll c856tlllr
noncomputable def c856tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a20004acb2a8849afb2c82e126becb216849afb2c82e0f6becb21683dafb2c85aa0049a80a883dafb2caa20f6becb0a8849afb2c
noncomputable def c856tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20babdaf43485aa66bd0d0a8abdaf434aa2af6bd0d2a8a99af43482e0004acb21680012b2c2a2a66bd0d20ba99af434
noncomputable def c856tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922725321516) c856tllrl c856tllrr
noncomputable def c856tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249086543520) c856tlll c856tllr
noncomputable def c856tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa20f6bdb620ba801243485aa00490d0a883daf6d885ab26bd0d0a8a80124342a2b26bd0d2a8ac9af43482eb26bd0d2a8a8012434
noncomputable def c856tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x216800126d82a200049b62a8800126d882e00049b620b849af6d885a0f6bdb60a8849af6d8aa2126bdb6216849af6d8
noncomputable def c856tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248480061144) c856tlrll c856tlrlr
noncomputable def c856tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1705b5edac15d50d7b6b06d5435edac14416d7b6b0405435edac10000d78ca0400000cd7950000d7b5e5515435edac1
noncomputable def c856tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1705824dac15d500936b06d54024dac144160936b04054024dac1442cd7b6b0570b35edac1b42cd7b6b05154024dac1
noncomputable def c856tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3093909396161) c856tlrrl c856tlrrr
noncomputable def c856tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c856tlrl c856tlrr
noncomputable def c856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296395789364) c856tll c856tlr
noncomputable def c856trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb416d7b5f56d5435ed7d54416d7b5f55705b5ed7d50150d7b5f5515435ed7d5442c0936b0570b024dac1b42c0936b0575435ed7d5
noncomputable def c856trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d05824d7d5b5500935f55105824d7d55c160935f55154024d7d55c2cd7b5f56d0b35ed7d501500935f55754024d7d5
noncomputable def c856trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1171240441813) c856trlll c856trllr
noncomputable def c856trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5400cd83e015003360f915400cd83e5d5003360f9105800091a5c2c0935f56d0b024d7d501500000c09705800091a
noncomputable def c856trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d05b5ed83eb550d7b60f9105b5ed83e5c16d7b60f915435ed83e5c1603360fad0580cd83e0150d7b60f975435ed83e
noncomputable def c856trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169708341310) c856trlrl c856trlrr
noncomputable def c856trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1171186309077) c856trll c856trlr
noncomputable def c856trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x442c09360f9105824d83e5c1609360fad05824d83e455009360f9754024d83e5c2cd7b60fad0b35ed83e015009360fad54024d83e
noncomputable def c856trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x170b000094a5c16000252ad05800094a442c000252ad54000094ab42c09360f9154000094a5d500002529105800094a
noncomputable def c856trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1583503169598) c856trrll c856trrlr
noncomputable def c856trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a883daf5b782e066bd6de16819af5b72a20f6bd6dca8819af5b72a2000196dea8800065b782e000196dea8819af5b7
noncomputable def c856trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x216800125b72a2000496dea8800125b782e000496de0b849af5b785a0f6bd6dca8849af5b7aa2126bd6de16849af5b7
noncomputable def c856trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248480060855) c856trrrl c856trrrr
noncomputable def c856trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095329245514) c856trrl c856trrr
noncomputable def c856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1171240441918) c856trl c856trr
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3093855263425) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12935ef6bccd7824d6bda03340030000), (unpackWindows 20 3 5 0xb42cb85910b42d582eb5454a8ac2d082e15440a885a0b5c16882ed542ea8455002a00028000), c856t⟩
theorem c856tllll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tllll.values = true := by
  decide +kernel
theorem c856tlllr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlllr.values = true := by
  decide +kernel
theorem c856tlll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923461015200) c856tllll c856tlllr (by decide +kernel) c856tllll_closed c856tlllr_closed
theorem c856tllrl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tllrl.values = true := by
  decide +kernel
theorem c856tllrr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tllrr.values = true := by
  decide +kernel
theorem c856tllr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922725321516) c856tllrl c856tllrr (by decide +kernel) c856tllrl_closed c856tllrr_closed
theorem c856tll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249086543520) c856tlll c856tllr (by decide +kernel) c856tlll_closed c856tllr_closed
theorem c856tlrll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlrll.values = true := by
  decide +kernel
theorem c856tlrlr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlrlr.values = true := by
  decide +kernel
theorem c856tlrl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248480061144) c856tlrll c856tlrlr (by decide +kernel) c856tlrll_closed c856tlrlr_closed
theorem c856tlrrl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlrrl.values = true := by
  decide +kernel
theorem c856tlrrr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlrrr.values = true := by
  decide +kernel
theorem c856tlrr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3093909396161) c856tlrrl c856tlrrr (by decide +kernel) c856tlrrl_closed c856tlrrr_closed
theorem c856tlr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c856tlrl c856tlrr (by decide +kernel) c856tlrl_closed c856tlrr_closed
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296395789364) c856tll c856tlr (by decide +kernel) c856tll_closed c856tlr_closed
theorem c856trlll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trlll.values = true := by
  decide +kernel
theorem c856trllr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trllr.values = true := by
  decide +kernel
theorem c856trll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1171240441813) c856trlll c856trllr (by decide +kernel) c856trlll_closed c856trllr_closed
theorem c856trlrl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trlrl.values = true := by
  decide +kernel
theorem c856trlrr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trlrr.values = true := by
  decide +kernel
theorem c856trlr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169708341310) c856trlrl c856trlrr (by decide +kernel) c856trlrl_closed c856trlrr_closed
theorem c856trl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1171186309077) c856trll c856trlr (by decide +kernel) c856trll_closed c856trlr_closed
theorem c856trrll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trrll.values = true := by
  decide +kernel
theorem c856trrlr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trrlr.values = true := by
  decide +kernel
theorem c856trrl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1583503169598) c856trrll c856trrlr (by decide +kernel) c856trrll_closed c856trrlr_closed
theorem c856trrrl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trrrl.values = true := by
  decide +kernel
theorem c856trrrr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trrrr.values = true := by
  decide +kernel
theorem c856trrr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248480060855) c856trrrl c856trrrr (by decide +kernel) c856trrrl_closed c856trrrr_closed
theorem c856trr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095329245514) c856trrl c856trrr (by decide +kernel) c856trrl_closed c856trrr_closed
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1171240441918) c856trl c856trr (by decide +kernel) c856trl_closed c856trr_closed
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3093855263425) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 21773892477
noncomputable def c857tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0019a80002bdaf40c000b26bd030002800040c0000000060000019af1800000f6bc60000299af40c
noncomputable def c857tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2b26becb0a8abdafb2cadaaf6becb0a8a99afb2c000b26bda80a8a8006b2cadaa001acb2b6a99afb2c
noncomputable def c857tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735770272) c857tlll c857tllr
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x150d7aeb0515b00cbac1b56c032eb0400035ed7950000d78ca0400000cd7950150032eb06b6a80126d8adab26bdb60a8a80126d8adaaf6bdb60a8a8012b2cadaa004acb0a8abdaf6d82a2b26bdb600000003281
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2983603141420) c857tll c857tlr
noncomputable def c857trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1500935f5515b35ed7d5b56cd7b5f56d5b024bac1b56cd7aeb04054024bac1456c092eb0405435ed7d5
noncomputable def c857trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150d7b60f915b00cd83eb56c03360fad5b000091ab56c0935f540540000302456c000246805400cd83e
noncomputable def c857trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192661145557) c857trll c857trlr
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xada000496deb6849af5b72a2000496deb683daf5b7ada066bd6dca883daf5b72a2126bd6deb6800065b7b56c0002528a8800065b7b56c09360fad5b35ed83e015009360f915b024d83e456c0002528a8819af5b7
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192715278398) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192715270849) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12935ef6bccd7824d6bda03340030000), (unpackWindows 7 3 5 0x16ad915b56d52a2a02a00028000), c857t⟩
theorem c857tlll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlll.values = true := by
  decide +kernel
theorem c857tllr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tllr.values = true := by
  decide +kernel
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735770272) c857tlll c857tllr (by decide +kernel) c857tlll_closed c857tllr_closed
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2983603141420) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trll.values = true := by
  decide +kernel
theorem c857trlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trlr.values = true := by
  decide +kernel
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192661145557) c857trll c857trlr (by decide +kernel) c857trll_closed c857trlr_closed
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192715278398) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192715270849) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 23053892477
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc433cc003c403f0000c030300ccc0300c
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cfccccec00fcccc2033f4c00230308c0ce
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 541892477
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f40023f300f10fc4c0c3c30f3000c0c300fc0ccc
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0f0cecf38003003b00ecc0b0c2cf0b30e
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 1181892477
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3330fcc03c43f0303033000c0c303cc0f0c
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33c33b3ce30cf00ecc3b0c2cc080c2cf080ce
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 1325892477
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca0511b800044ca46e000113114a19afa44015066be910a8a19afa44a52866be91111b80066a0a454000266000280066a0000a66bd0300000000180000066bc600002800040c4454000266291b80066a0
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa52200194dca888006537452200194dd14a00cd8be015003362f8a8a00cd8bea52803362f8054000030245220335f7694880cd7dda522004eea400000cd7952a22004eea51488013ba92a220335f763740000302
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56504961) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x335e03340030000), (unpackWindows 11 3 5 0x148dd11bd29445285452948a2912a2202a00028000), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56504961) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 2605892477
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c43fcc300c4300c0ffc33ff00cf3333f000fc033f00c3c000300c0c33030cc3c00ff0
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcc33f33cf33ff8c0fe30ffb300f33ff4c3fd03ff4c0fd300f400fd00ff4c002
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 3885892477
noncomputable def c863tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a22004aea000280066a0000b2bd5a80002d6f56a0000a000103000299af40c0000000060000019af180000156bc600002d5af40c
noncomputable def c863tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x540257ac50000d78ca0400000cd79500017ab5e562a8d6f5ba82a232bd6ea22a8caf5ba82a235bd6ea00000003281
noncomputable def c863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381693660072) c863tll c863tlr
noncomputable def c863trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1515000094a4454000246805400cd8be01517ab62f95155eb7ac55454095eb140545eb7ac544557adeb140540000302
noncomputable def c863trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22a8d6f555f2a235bd54de2a8801255f8aa32bd557ca8880065375454095e3591155eb78d654557ade358a88caf5537
noncomputable def c863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173870704854) c863trl c863trr
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173870705349) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17adc12bd6f595ea004aad799afbd5a03340030000), (unpackWindows 7 3 5 0x11544a88aa2a445402a00028000), c863t⟩
theorem c863tll_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tll.values = true := by
  decide +kernel
theorem c863tlr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlr.values = true := by
  decide +kernel
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381693660072) c863tll c863tlr (by decide +kernel) c863tll_closed c863tlr_closed
theorem c863trl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trl.values = true := by
  decide +kernel
theorem c863trr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trr.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173870704854) c863trl c863trr (by decide +kernel) c863trl_closed c863trr_closed
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173870705349) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 7725892477
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3000f10c030f00c00f3003f0000303030000c0c0303c0c0c00c
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fcc03fc002003f8c0fe0000b000203fc400fd0c3f4c002
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 9005892477
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03003f003fc030f0000c030300f0c03cf0
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf4cc3d30cf40ff10cf303fcc003c4c03d
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff8c0fe333f8c30200ff4c00233008cf02
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0fcc03f3c0fccc3f30cf
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 14125892477
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15009de91000000032812a2801de91114a0077a44a52801de91000299af40c4456000266000019af180000000006029158000180000a000103000280066a0
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a2200196dd14880005cfa528000e378a8a00138dea522000163c0540000302015003362fa9488003bad00000335e551488003bad2a22004eeb514a00038de
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56504961) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x999af019a00180018000), (unpackWindows 9 3 5 0x529445285452948a2912a2202a00028000), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56504961) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 15405892477
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400035e32812a2201be8b2348806fa2ca4560000a04002800040c000a66bd0322b98000180000000006022b28000180000066bc60000280066a0
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2348800058f2a2200196dd11a00038bea468000e2f805400cd8be4456000df3691580037cda456000de5400000cd795445600026640540000302
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1174002481045) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19af019a00180018000), (unpackWindows 9 3 5 0x523444691a44a88d22b445602a00028000), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 2) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1174002481045) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 16685892477
noncomputable def c868tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5b56a0000b56bd03000280066a0000b26d5a80002800040c0000000060000019af180000156bc60000299af40c
noncomputable def c868tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8da356d6cb0a88d5b5b2c8ae356d6cb22b8c9b5b2c8ae2004acb23688012b2c2a2326d6cb2368c9b5b2c
noncomputable def c868tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723836283692) c868tlll c868tllr
noncomputable def c868tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812a2356d5b622b8d5b56d88da356d5b622b8c9b56d88ae20049b6236880126d82a2326d5b62368c9b56d8
noncomputable def c868tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c6c0936b16d15824dac5446c0936b15115824dac500000335e5400036ad79501500936b15715824dac5
noncomputable def c868tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56504961) c868tlrl c868tlrr
noncomputable def c868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723836282584) c868tll c868tlr
noncomputable def c868trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1115800091a5c6cdab6b16d1b36adac501500000c0ad15b6adac50150dab6b15115b6adac55c56dab6b1511b36adac5
noncomputable def c868trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c56093635ad1b000094a4456093635911b000094a0150dab62f9715800094ab456000252971b000094a
noncomputable def c868trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549420222) c868trll c868trlr
noncomputable def c868trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d1b36ad8d6b456dab635911b36ad8d65c6cdab6359115b6ad8d6446c093635971b024d8d6b46c0936359715b6ad8d6
noncomputable def c868trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8da356d56dca88d5b55b78ae356d56de2b8c9b55b78ae200496de36880125b72a2326d56de368c9b55b7
noncomputable def c868trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723836233143) c868trrl c868trrr
noncomputable def c868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098150230230) c868trl c868trr
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099626625733) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2adac9b5002556bccd7b6ad049a03340030000), (unpackWindows 12 3 5 0xb46cb8d911b46d18ae25446d15ae2b445602a00028000), c868t⟩
theorem c868tlll_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tlll.values = true := by
  decide +kernel
theorem c868tllr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tllr.values = true := by
  decide +kernel
theorem c868tll_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723836283692) c868tlll c868tllr (by decide +kernel) c868tlll_closed c868tllr_closed
theorem c868tlrl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tlrl.values = true := by
  decide +kernel
theorem c868tlrr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tlrr.values = true := by
  decide +kernel
theorem c868tlr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56504961) c868tlrl c868tlrr (by decide +kernel) c868tlrl_closed c868tlrr_closed
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723836282584) c868tll c868tlr (by decide +kernel) c868tll_closed c868tlr_closed
theorem c868trll_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trll.values = true := by
  decide +kernel
theorem c868trlr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trlr.values = true := by
  decide +kernel
theorem c868trl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549420222) c868trll c868trlr (by decide +kernel) c868trll_closed c868trlr_closed
theorem c868trrl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trrl.values = true := by
  decide +kernel
theorem c868trrr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trrr.values = true := by
  decide +kernel
theorem c868trr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723836233143) c868trrl c868trrr (by decide +kernel) c868trrl_closed c868trrr_closed
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098150230230) c868trl c868trr (by decide +kernel) c868trl_closed c868trr_closed
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099626625733) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 21805892477
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc400fd0cf303fcc003c40ff00ffc003f0000c030300cfc0300c
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ffcfffccffecc0ff30ff30008c0fe30ff40ffd33ff4c3fe
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 2) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 23085892477
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fecc0fc0ff1003f4c0020c03033cc000c0303000fc000f1
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 573892477
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70023f300f10fc4c0c3c30f3000c0c300fc0ccc
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0fecff80c3c0f833ecc0b0c2cf0b33e
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 1213892477
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3330fcc03c43f0303033000c0c303cc0f0c
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30ffb3fe33cf03eccf83c2cc0b0c2cf0b0fe
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 77900477
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f130fc700f1fc33000f100fc430cccc3333030000c030300c030f0cc
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003b0003f03f4c0023003800fdc03f4f3f10cfc733f1fcfc4c0fd
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 141900477
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f1c0fc400f1fc3300031c03c430cccc3333030000c030300c030f0cc
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00ec000cc002303f7c0fd3003bf3f1003f733f1f0fc433f13cfc700fd
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 205900477
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f1303c7c0f1003c4f0ccfc33300f10c330300ccc0303030000c30030cc0c330cc
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300033003bc00e00008c0fdf03f4c002003f4f3f1fcfc433f130fc7c3f1ccfc700fd
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 269900477
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f130fc700f1fc33000f100fc430cccc3333030000c030300c030f0cc
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c000cc00ef03f4c002f003800fdc03f4f3f10cfc733f1fcfc4c0fd
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 461900477
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f0cc300c7c0310c03030cc000c03030cc0c0f0cc
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000cc0023003bc00e003f4c0fd0cfc4f3f1fcfc7c0fd
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 525900477
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c00fd30008c00e0c33000f1000c030300c03003f1
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 717900477
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f130fc700f1fc33000f100fc430cccc3333030000c030300c030f0cc
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003b0033f03f4c0023003800fdc03f4f3f10cfc733f1fcfc4c0fd
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 845900477
noncomputable def c880tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc033000c0c0333030000c300300c0c0000c
noncomputable def c880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4c0f1f03c400f1cc330f0ccfc33300f1
noncomputable def c880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c880tll c880tlr
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00ccc00ef0038c002f03f400020c00b00fdfcfc400fdccfc4c3f1f0fc433f13cfc4c0fd
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c880t⟩
theorem c880tll_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tll.values = true := by
  decide +kernel
theorem c880tlr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tlr.values = true := by
  decide +kernel
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c880tll c880tlr (by decide +kernel) c880tll_closed c880tlr_closed
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 909900477
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc7c3f100fc400f1c03c703f13c33030cccc3333030000c030300c033f0cc
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033c00ccc00ef00383033f03f700fd303f7f3f1ccfc4f3f1003f4c002
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1037900477
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c330f0ccfc333c0f0000c03030303c0300c
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ccc00ef003800fd0cfc4f3f1fcfc4c002
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1101900477
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1f03c4f0ccfc33000f10c033300c000c03030cc0c030cc
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00ec00cfc0fd30008c00efcfc400fd0cfc733f13cfc4c0fd
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 2) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1165900477
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd033f43ccc003c403f10fcc0300c000c030300ccc030cc
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f3c3fcf0033c03cf0cf330038c30e30308c3c233f08cf0e
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
