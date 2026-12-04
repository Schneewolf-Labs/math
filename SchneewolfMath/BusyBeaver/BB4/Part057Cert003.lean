import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def c501M : Machine 4 := unpackMachine4 24132645287
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400044c92816e1c002b511cdc000ad44001ca8ab5100e7000ad44739c002b5130dc000010000000000401cdc0000100017005464630e7000ad44
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x544c08002800050a6e1c0055ba5cdc00156e9001ca8d5ba40e700156e9739c0055ba5b868002be1739a000af870e68002be1000aa8caf870e700156e9
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61874383841) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x739a000315b0e68000c566e1c0545cd9cdc0151736016e05455280e70151736739c0545cd8002aa26c26c36e00014280004551716001c0545cdb0e70151736
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e1a002a37c002aa2a8df039a002a37dce6800a8dfc39a002a37f0ed0000aab6e340002aac000000a897039a05471580002a2648373b40002aac0ed0151aab
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1891530443862) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983066932490) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x151545400295130000), (unpackWindows 12 3 5 0x7370dc3b0e739ce039c0039b86e1cd739a07340028000), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61874383841) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1891530443862) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983066932490) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 24132645327
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1300803130c4f31c30000c0003000cc0030c
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0ce0ccc03ff308c0e3c0bf020308f0e
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 24132645347
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1300803130c4f31c30000c0003000cc0030c
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0ce0ccc03ff308c0e3c0bf020308f0e
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 24132645367
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c0230c4f3103c400c0c333000003000c300031
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f00cc33300fcc0e3c380c23c0bf02f3080ce
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 24132645387
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230c4f3103c400c0c333000003000c300031
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0330ccc03f3038f0efc080c2f3080ce
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 24132645447
noncomputable def c506tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a076e60006dc476dc002b7100072a2adc46318001b711cc60006dc40000000040005c0151918dd7800024a00e60006dc4
noncomputable def c506tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00014299ba800030276ea0000c08000015130203b60546aa4002aa32be163360002a65ccd8000a99dbb60002aa5dba8012bf1
noncomputable def c506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72127105) c506tll c506tlr
noncomputable def c506trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdb9803459b98c600d166e731803459b80e600d166e016e05455280ed8151756000aa89b099dba800ae46dd6e000152b6ed8151756
noncomputable def c506trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aa2a8df03b6001a35f6ed80068d776ea002a37d8cd80068d776dc03459b80002a264830000002a25dccd80068d7
noncomputable def c506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879905902) c506trl c506trr
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72685334) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xa8aa2a0014a8980030000), (unpackWindows 13 3 5 0x6ddb03b6e66d8cdbb7576dc003b6e601cc7318c6300028000), c506t⟩
theorem c506tll_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tll.values = true := by
  decide +kernel
theorem c506tlr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tlr.values = true := by
  decide +kernel
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72127105) c506tll c506tlr (by decide +kernel) c506tll_closed c506tlr_closed
theorem c506trl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506trl.values = true := by
  decide +kernel
theorem c506trr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506trr.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879905902) c506trl c506trr (by decide +kernel) c506trl_closed c506trr_closed
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72685334) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 24132645467
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230c4f3103c403c0cf33000003000c300031
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0ccc03f30fcc0e3c38cc2fc080c2f3080ce
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 24132645527
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1300833100c4c313cc70c000f33000003000030033c
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f033833330ffcc230380c23c0bf023308f0e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 24132645547
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1300803130c4f31c30003c0003000cc0033c
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0ce0ccc03ff308c0e3c0bf020308f0e
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 24132645567
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1300803130c4f31c30003c0003000cc0033c
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc0ce0ccc03ff308c0e3c0bf020308f0e
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 24135845207
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2cc3083002cc00800c2303c40cf1000000031300c4ccf1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc003f300fc033f0cc3b330e0f30b3cc2cc0380333
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 24139093207
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b00230080f1000030000c40cd
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333cccf0e030b0c23038c33
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 24139173207
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02030b002300b3020cc40f100003c000c40fd
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3333ccc03f3038f0e330b3c23f08c33
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 24142245207
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e3308f02030bcc2ffc7cf13fc40f1000003133c4c02
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfc03fc0ff33fcccf0330cccccefc380cef33b0f3
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 24148645447
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f1300bc0200c4c31000030000f0f31
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0ccc03f30fcf0e030bcc230380ce
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 24164661207
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc343002cc034ccf10c034330d303c40031300c4f0c000000f0003f3000cf1
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33f000ff333e00cccc03fcc0f83cc2cf30b30c20030830c203308333e
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 24164669207
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x23c340cd30340f1003430df303f003303c000000c003c00031
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0cccf3300cc33e3cf8c3300f80c2c30b30230083023c08c3e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 24164701207
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3e0ccc0c23008f0230f8c0d03c400df300000f003f0000c4f0d
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 24164709207
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303403103c400d3c03f000000c00f003cc0
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3e00cc333030803e0008c023c08c3e
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 24164717207
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cf83330308c023c08c3e303403103c7f000003c00f300f0d
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 24164733207
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cf83330308c023c08c3e30f403103c7f000003c00f300f3d
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 24164797207
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00c40f130f7cc00003c00fc03fc0
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33300fcc3e3c080c20f08f3e
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 24167853207
noncomputable def c523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c70c00003000cc00031
noncomputable def c523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bf0d300bc0d03c7cf13034f0d
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c523tll c523tlr
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfc03ff3f833330fc0fe3cfbf3e30fbf02030bcc2f0f8cfe
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tll.values = true := by
  decide +kernel
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tlr.values = true := by
  decide +kernel
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 24167933207
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08c02f008f3d30f7c3dfcf40f1f0c7f31f300000f003f0000c7cf1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f00ffcfe0cccc3f03f8f3efcf8c3e030bcc2f0f8cfe
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 24171045207
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03f30fc0fe30f8f3e0ccc0c23c0bf02300800000c40f1f00bcc2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 24385541427
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3100c4c313ff3cfc0ff3ffc03f0c3cf0f3c000000c0000f0cfc
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0c30f0cc0230f7c3df008c3f
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 24385589427
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33100f033c00c40c00000c003c00cc0
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0c0c300fc0c20cf4c023c08cc2
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 24385453447
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc02030c03f303403130c403c000300003f0c02
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 24385461447
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b03130c4c0d03f30fc000003cc0f0031
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ffcf0cfc3c30ccc30f0c03f
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 24385469447
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f30fc0c3f008c030f0f00230c4c0d03f0000c00003c00c4c02
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 24385477447
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b03130c4c0d03f30fc000003cc0f0031
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03fc0fcc3f0f0f3c3030f0c3330cfc3
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 24385493447
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130340fc000003c00c4c02
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 24385501447
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc02030c03f3034c3100340fc000003c00c4c02
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 24385517447
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130340fc000003c00c4c02
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 24385533447
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc02030c03f30f403130c403c0003c0003f0c02
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 24385541447
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff4cfd30f7c3df3f403130c40fc000003c0ff3c31
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c3f0080c300fc0ff
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 24385549447
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130f40fc000003c00c4c02
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 24385557447
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c02f0c4c3d33f43fc00c403c000300003f0c31
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c3f00c0c300fc0ff
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 24385573447
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130f40fc000003c00c4c02
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 24385597447
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fcc3130f40fc000003c00c4c02
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 24391845547
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc300ff0c3303bc0e030ccc3
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 24449541207
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff403d30f4c310000031f0c7c3d
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c3f0080c300fc0ff
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 24449557207
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f030f0c3330f03d300b031000003100f4c03
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 24548773207
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc40c00000c003c00cc0
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc03e3008f02330833e
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 24551853207
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0c0fe030c03ff008c0d3008031000300030c403e
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 24551933207
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0c0fe030c03ff008c3d30080310003c0030c403e
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 25025445247
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc3cccf3f3cf031300bc0c0000c0c00c40f3
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 25025461267
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c0c4c0df037c0c0003c003030031
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f330cfc3303cccf3
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 25025493267
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30cc0f33008002c0080330034c0c00c7c000000c000030c0d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 25025501267
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300ff0023008c3300c400d0003c003030c0d
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 25025517267
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230cc0f300c4c0d0003c003033002
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 25025461287
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcf300ff0f3c0cc0f333cf00dc0c400df0300003000c0c00c4c02
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 25025509287
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c008c033003cc00310000330000c030c00d
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 25025541287
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff33c0c0000c003030ccc
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0230c403dc0f7c02
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03fc0fcff3f3cc3f3cfcfff3
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 25025589287
noncomputable def c555tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c0c330330cccc30f30ccc030f00c0000330000c033f00c
noncomputable def c555tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff33f3cc0ff30ffccff33033ccfc3303ccc3f330f3cc
noncomputable def c555tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c555tlll c555tllr
noncomputable def c555tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0c2300cfc0330c30b30c2300f7c03d0c008f0c2
noncomputable def c555tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3ccccf3f33cc3cf33c3cff0f3f03cc30f3cc3cc0cf3
noncomputable def c555tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c555tlrl c555tlrr
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c555tll c555tlr
noncomputable def c555trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff30ffcf3ff3ccfccf3f3ff3cc03f30cfcff3f3
noncomputable def c555trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ff333f3ccfff33f30cffc33f300ffc03f00cfc333f
noncomputable def c555trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c555trll c555trlr
noncomputable def c555trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffffcff00ffcc3ff0f3ff3cff033fcccfff33fcfcff
noncomputable def c555trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc3fffcfffcffff03ffccfffccffcf3fffcfffcfff
noncomputable def c555trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13311) c555trrl c555trrr
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c555t⟩
theorem c555tlll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlll.values = true := by
  decide +kernel
theorem c555tllr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tllr.values = true := by
  decide +kernel
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c555tlll c555tllr (by decide +kernel) c555tlll_closed c555tllr_closed
theorem c555tlrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrl.values = true := by
  decide +kernel
theorem c555tlrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrr.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c555tlrl c555tlrr (by decide +kernel) c555tlrl_closed c555tlrr_closed
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trll.values = true := by
  decide +kernel
theorem c555trlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trlr.values = true := by
  decide +kernel
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c555trll c555trlr (by decide +kernel) c555trll_closed c555trlr_closed
theorem c555trrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrl.values = true := by
  decide +kernel
theorem c555trrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrr.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13311) c555trrl c555trrr (by decide +kernel) c555trrl_closed c555trrr_closed
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 25025461427
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3cc03fc3ccc0203cccf33034031c0c4c3c0003c00f0f3c0d
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 25025541427
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff0031f0c4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3f0080f300fc0ff
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 25025453447
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f33fc30f3c3c0003000c0f30fc
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdf0c4c0d00c703130c7c0d
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f33fcfff333cfcf3f0080f3c3cc3f3
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 25025461447
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7ffc00c703133f3cfc0000c3cf0f0ffc
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020f373cdff370cdc037c0d0337ccd
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03ff3cc3f303cf0f333cf3f3
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 25025477447
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4ffcfff0031f0f0cfc0000c0030f3cfc
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033300bc0200cfccd003700df037fcd
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3c3cccf3f3cf3f3
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 25025501447
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00bf0023c3340c0d0cc34fccd3f0c400313c0c43c3c00000303c0cff0f331
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff00ffcf33f3c0fcfc3f0c3fc00f303fcff0c2ff00bf302ff308003f
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 25025517447
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc310cff000313c0c430fc00000303c0f0f03cfc
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0083002fc008f0cd3c034fc0d3cc34fccd
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c562tll c562tlr
noncomputable def c562trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f03fcc003f0c0fc00f3fcc0bf0c2ff30803f3
noncomputable def c562trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0cff0f3fc00ff3f0fc333f3ccfc30ff
noncomputable def c562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15423) c562trl c562trr
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562trl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trl.values = true := by
  decide +kernel
theorem c562trr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trr.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15423) c562trl c562trr (by decide +kernel) c562trl_closed c562trr_closed
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 25025533447
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3df3f7c31fff003130f4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3300bc020fcfc3f
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 25025541447
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bc3df3f7ffd3ff00310000c3c33f3c31
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 25025557447
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c0230f7c3df3f4ffc00c4c3c0003c0033f3c31
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3f0cc0f300fc0ff
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 25025573447
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c02f0c7c3df3f4ffcfff0cfc0000c3cf3f0031
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 25025597447
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bc3df3f7ffd3ff00310000c3c33f3c31
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 25025461487
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcf300ff0f3f0cc0f333cfc0dc0c4c0df0f0000f000c3c00c4c02
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 25025541487
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bc3130f7c3d33f0ffc0003c0030f0031
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 25025541547
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f40fdf3f4031f0c4cfc0000c3c3ff0c3d
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3300bc020fcfc3f
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 25089453247
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c43cccf30031c0300cc000300000330cc
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf0340cdf0c400d3034ccd
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f33fcfff333cfcf3f0080f3c3cc3f3
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 25089453267
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc008f002fc33430cd3c3370002cc0c400310c0c4c00c00000c000f0030300d
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03ff303f000fc303f003ff33f33cfcc03f3f00cc00f30cfcff3f3
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 25089453287
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c70cc0003000c0333cc
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300bc0200ccfcdf034ccdf337fcd
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fffcc03fc0ff3f333cfcf30fccff3
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 25089453367
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0fcfc0203cc03f3334c31303700c000300000c4c02
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 25089453447
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c70fc0003000c0f33fc
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc02f008fcdf034ccdf337fcd
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fffcc03fc0ff3f333cfcf30fccff3
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 25089453487
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c70fc0003000c0f33fc
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300bc0230ccfcdf034ccdf337fcd
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fffcc03fc0ff3f333cfcf30fccff3
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 25089453567
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd30c4f31303703cccf33000003000c300031
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff00fcc3f0cffcc203cff02f008f0233083f3
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 25089461207
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc3cccf3f3cfc0d300b031000003130340f3
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 25108669207
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0d0c0340c0d3ccc4fc310ccc4000d3c0c400310c0c43c000000030000cc003c31
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc08c3023f008cc020f00bfc02fc00830023c00800020f33433cd300080c02
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc3c33000ccc0ce3333830333303bfcc23003bf0c2fcc08f0c23f308c30e
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc03ff0c3fcf33f003fc0cff3f0fcf03f0f0fc003f00fcc0ff30c0fc333f
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 25089477207
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cfc02ff34c02c0cfccdf034ccd30c400000c70313034fcd
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3fffcc3f3cfccff300fc0ff
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 25089493287
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f03cfc0200cc3f33334c31303430c000000c00c4c02
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 25089493367
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x23008c0d3c34ccd00c4c31000000c0c30f31
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03f30fcf3f00cc0f33c0bf02f3083f3
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 25089493387
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c0d3c34ccd00c4c31000000c0c30f31
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03f30fcf3f00cc0f33c0bf02f3083f3
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 25089493487
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c000003c30f033c
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bfcd300bccd3037c0d3334fcd
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c584tll c584tlr
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f3fcfff3f3cfc3303cccf30fccc3f
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 25124709207
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd000830d0034c0d3c3403130c4f000000c003300f31
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc03f03cc3f330fc03e0cfbf02f008f02f308033
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 25089541207
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bcfd3ff7ffd30f7c3d0000031f0c4cfd
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 25089557207
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc02f00bc3330f4cfd0000031f0c4ffd
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 25089573367
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc023cf4cfd3ff4c313cc43cc00000cc00c4c3d
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f300fcc3fff080333c0bf02f3080f3
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 25156645247
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002c00c43031cc0c7c00c00000c000300300031
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cff0ce003cf30ce0c03b300e0c338f0ce
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcc33f3ccfccc3f3f03cc03f3c0fcfc3f3
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303ff303f000ff003f0c0fc00ff
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 25156645447
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338f0ce0c008f0020c03800310c0c4c03c00000c000f00f33031
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ff0c0ff303f003fcf3f3fcfcc33f3003cc03f3ccfcc003f
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 25159845207
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc3cccf3f3ccc0ef03b031000003130080f3
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 25188661207
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3cc03fc3cfc3e03cccf33008c0df0340310003c00c0c4c3e
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 25188677207
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcf300ff0f3c0cc0f333ccc3ef034c02c0c4000f0000313037c3e
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 25188701207
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c3e03cc00d0003c0000c4c0d
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 25188709207
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc3e300803e00cc00d3037c000000c0000c4002
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 25188717207
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03ccc0d0003c0000c4c02
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 25412645247
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc4f3f130fc7c3f10cfc7003100fc7c00c00000c00c000c703f1
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc00ff00f3303cfc0f33c33bf0ce0c00830cecc33800f3
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part057
