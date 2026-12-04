import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c505M : Machine 4 := unpackMachine4 9994877217
noncomputable def c505tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04002d5b9aa856a156e6aa15abd5b9aa8000b26e6aa15a849b9aa80000000060000055a91800001c6a46015abc9b9aa8
noncomputable def c505tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ad49b2bc182b4004af06ead0012bc12ab526caf040028006ba9000126b8a040003735695000126f1a54aad0012bc1
noncomputable def c505tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 55718529) c505tlll c505tllr
noncomputable def c505tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ad49b26dd82b40049b76ead00126dd2ab526c9b7400280126dd2ab4dcd6f060ad3735bc1bab4dcd6f04aad00126dd
noncomputable def c505tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5566add26000b56a5438002f1a950e016e000246805500003022ab4dcd5b760ad37356ddbab4dcd5b74002800050e
noncomputable def c505tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207612540637) c505tlrl c505tlrr
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207612541889) c505tll c505tlr
noncomputable def c505trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad9378eaead37358362ab526f20d8002824de3abab526ca0d8aad373583682b4004a0daead001283682b526ca0da0ad3735836
noncomputable def c505trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abd5b955656a126e55595abc9b955656a156e55595a8364d94a56ae00025295a8024d94a56ae09365295abb64d94a
noncomputable def c505trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488206170442) c505trll c505trlr
noncomputable def c505trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x378d48356a009365c95a8364d97200019ab520f50566add66d5d4093759b505364dd66d5d4d93759b57566add66
noncomputable def c505trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357566adcebd5d4d9373ac05566adcebd4159ab73ac055364dceb015409373af505024dcebd5d409373af505364dceb
noncomputable def c505trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2414359) c505trrl c505trrr
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3643476860262) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22875266342) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x49bcab7326e5b9ac9b20024de37356b64d049bc6a6ad48000), (unpackWindows 10 3 5 0x2ead415a2ab4ad5d5a86aead41402a80028000), c505t⟩
theorem c505tlll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlll.values = true := by
  decide +kernel
theorem c505tllr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tllr.values = true := by
  decide +kernel
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 55718529) c505tlll c505tllr (by decide +kernel) c505tlll_closed c505tllr_closed
theorem c505tlrl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlrl.values = true := by
  decide +kernel
theorem c505tlrr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlrr.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207612540637) c505tlrl c505tlrr (by decide +kernel) c505tlrl_closed c505tlrr_closed
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207612541889) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trll.values = true := by
  decide +kernel
theorem c505trlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trlr.values = true := by
  decide +kernel
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488206170442) c505trll c505trlr (by decide +kernel) c505trll_closed c505trlr_closed
theorem c505trrl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trrl.values = true := by
  decide +kernel
theorem c505trrr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trrr.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2414359) c505trrl c505trrr (by decide +kernel) c505trrl_closed c505trrr_closed
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3643476860262) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22875266342) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 10634877217
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002300803d30f4f3d30c4f3100c033000c40f1
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e3c380c3fc0b0c20c0b3023c0bcc2
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 11274877217
noncomputable def c507tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abd5b9aa856af26e6aa0002d5b9aa856a156e6aa0002c9b9aa80000000060000049a9180000156a46015a849b9aa8
noncomputable def c507tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad35d2bc12ab4004af060ad0012bc1bab4004af0400037356950000d48ca0400035c62810000d749a540028006ba9
noncomputable def c507tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c507tlll c507tllr
noncomputable def c507tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad35d26dd2ab40049b760ad00126ddbab40049b76ead3735bc1bab4d74af04aad3735bc182b4dcd6f0400280126dd
noncomputable def c507tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5a950e000126b8c08002800050e000b26a543aead37356ddbab4d749b74aad37356dd82b4dcd5b740550000302
noncomputable def c507tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245519025885) c507tlrl c507tlrr
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245519027137) c507tll c507tlr
noncomputable def c507trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ad35d283682b4004a0daead00128362ab4d74a0d805566add26000b26ba468055024dd260154e937498aad0012836
noncomputable def c507trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abc9b955656a126ba5295abc9ae94a56a126e55595a8000094a2ab4dcd60da0ad3735836bab4dcd60d95ab800094a
noncomputable def c507trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207591700534) c507trll c507trlr
noncomputable def c507trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66ad483d4159ab759b57566add660000e93520f5053a4dd6656af56e555b505024dd66d5d4093759b5753a4dd66
noncomputable def c507trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357566adcebd5d4e9373ac05566adcebd4159ab73ac0553a4dceb015409373af505024dcebd5d409373af5053a4dceb
noncomputable def c507trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2414359) c507trrl c507trrr
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488296056150) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561846554) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xab7326e5b9ab5d2002526bb356ba4d049b56a64d48000), (unpackWindows 10 3 5 0x2ead415a2ab4ad5d5a86aead41402a80028000), c507t⟩
theorem c507tlll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlll.values = true := by
  decide +kernel
theorem c507tllr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tllr.values = true := by
  decide +kernel
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c507tlll c507tllr (by decide +kernel) c507tlll_closed c507tllr_closed
theorem c507tlrl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlrl.values = true := by
  decide +kernel
theorem c507tlrr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlrr.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245519025885) c507tlrl c507tlrr (by decide +kernel) c507tlrl_closed c507tlrr_closed
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245519027137) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trll.values = true := by
  decide +kernel
theorem c507trlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trlr.values = true := by
  decide +kernel
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207591700534) c507trll c507trlr (by decide +kernel) c507trll_closed c507trlr_closed
theorem c507trrl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trrl.values = true := by
  decide +kernel
theorem c507trrr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trrr.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2414359) c507trrl c507trrr (by decide +kernel) c507trrl_closed c507trrr_closed
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488296056150) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561846554) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 11914877217
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf0e0c0fcc2fc0b0c2303bc023cf700203c403030c4f3130f7302
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 14090877237
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c7c0c00c30303030c31
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc0ef0f7002f00bc0e
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 14090877277
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00bc0230380f100c0c0c30c4c3d
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 14090877337
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff002f008c0e30c40f100c000c3030c3d
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 14090877437
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4c31f0c40f1f0f0cfc00c3c3030f3cfc
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30380fff3f7002f008cff
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 14090877457
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff303b002f0080ff30f7c3103c7c3c00c0c3c30c7c3d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 14090877477
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00bc0230380f100c0c3c30c4c3d
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 14090877597
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00bc0230380f100c0c3c30c4c3d
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 15370877217
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc023038c3d00c0c3103c7002
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 16650877217
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc023038c3d00c0c3103c7002
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 17994877217
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7c3100c303030c40f1
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc03f008c0ef038c3f
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 18634877217
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00bc3d33f7cfdf0c40f100c3c3030c4c3d
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff303bc3330fccff
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 20618877217
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8d00125d501500000c08a8c00127bd2a34004ab0400280125d50000b68ca040028006aa100000000600000496d1800000000ca04a8b00127ad
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150092edac000024b6970150093f16c054024fc630150092f4d91a8000094a000b25b503805a800091a2a34004a0b91aa800094a
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2525b41258000), (unpackWindows 4 3 5 0x2a3402a00028000), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 20682877217
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c16d40e01500000c08002800040e2a2c004173400280105cd2a280041734a8c00105cd2a2c00426e400280069a12a2800426e4000000328100000000600000416d1800000b68ca04a8c00109b9
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x150082ed6c054020ba630000082da5d169800084246260002108054020bb53461c00021091470000842459c0002108a8c001072e2a280041cb8a8b001072e0150082f0d91498000842
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24024975386) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2105b41058000), (unpackWindows 6 3 5 0xa8c15162a2802a00028000), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24024975386) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
