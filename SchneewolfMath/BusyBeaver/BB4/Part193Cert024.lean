import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c2196M : Machine 4 := unpackMachine4 21771471297
noncomputable def c2196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f3c40fdc3f40f1c3c4ccc00c0c30f330cf1
noncomputable def c2196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b03f0f3b3ce3f38c0e033bff2cfc8ff2003b0ce
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2196t⟩
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196tl.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196tr.values = true := by
  decide +kernel
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 21771479297
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303f30fc0ce0fc800e0f38cf103f4ccc00c0c3003c4032
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 21771495297
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc4ccc00c0c300fc0fcc
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc0ce00c83f200383ce
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 21771503297
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf10fc4fcc00c0c3033300f1
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc0ce00c83f200383ce
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 21771511297
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03f0fc800e0338cf103f4ccc00c0c3003c4032
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 21774567297
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc3cec0ff0ff3fc4cf10fc4fcc00c0ccc03c43f2
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 21780967297
noncomputable def c2202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f0fc83ceccfc0f133c4ccc00c03303f30ff1
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2202t⟩
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  decide +kernel
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 21848167297
noncomputable def c2203tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x832095b98b20c8000962c9b2000258b0ec8256e62c000ee5b9850003d56e614000000006000038003614000e95b9850ec8000962c
noncomputable def c2203tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b2155b98b0ec9b96e62c8326e5b98b26c9b96e62c3b20e5b98b20c8396e62c3b2695b98b20c9a56e62c9b2695b98b26c8396e62c
noncomputable def c2203tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665066456620) c2203tlll c2203tllr
noncomputable def c2203tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b2600558b26c8001562c3b2600558b20c9801562c9b2755b98b0ec8001562c9b2155b98b0ec9d56e62c832755b98b20c8001562c
noncomputable def c2203tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20c9b96e5b18320e5b96c66c8396e5b13b26e5b96c4003b96e5b1000095b8a04000396e281000e00256c4ec8396e5b1
noncomputable def c2203tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2203tlrl c2203tlrr
noncomputable def c2203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252799927852) c2203tll c2203tlr
noncomputable def c2203trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b2000556c66c9d56e5b13b2000556c60c800155b19b2155b96c4ec9d56e5b1000f55b96c4ec8556e5b1832155b96c60c9d56e5b1
noncomputable def c2203trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d80aae7080762dcb9c26418b72e7099362dcb9c20000b714e08000012b71e832600556c66c980155b100000194e080002dcb71e
noncomputable def c2203trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016162506161) c2203trll c2203trlr
noncomputable def c2203trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d804ae0ed93602ab74e01d8000123d9060000aa764d8b72dd3807602ab74e64d80aae7080762dcb74e6418b72dd3990602ab74e
noncomputable def c2203trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19360000ad764180aae0ed93602ab83b64180002b5d9362dcb83b64d804ae0ec0762dcb83b6418b72e0ec07602ab83b
noncomputable def c2203trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719598757947) c2203trrl c2203trrr
noncomputable def c2203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719600331202) c2203trl c2203trr
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665490081201) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xad56e72dc95b8155adcb025600240018000), (unpackWindows 11 3 5 0x1364e0c99d939b210640ec8326c641803b00038000), c2203t⟩
theorem c2203tlll_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tlll.values = true := by
  decide +kernel
theorem c2203tllr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tllr.values = true := by
  decide +kernel
theorem c2203tll_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665066456620) c2203tlll c2203tllr (by decide +kernel) c2203tlll_closed c2203tllr_closed
theorem c2203tlrl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tlrl.values = true := by
  decide +kernel
theorem c2203tlrr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tlrr.values = true := by
  decide +kernel
theorem c2203tlr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2203tlrl c2203tlrr (by decide +kernel) c2203tlrl_closed c2203tlrr_closed
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252799927852) c2203tll c2203tlr (by decide +kernel) c2203tll_closed c2203tlr_closed
theorem c2203trll_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203trll.values = true := by
  decide +kernel
theorem c2203trlr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203trlr.values = true := by
  decide +kernel
theorem c2203trl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016162506161) c2203trll c2203trlr (by decide +kernel) c2203trll_closed c2203trlr_closed
theorem c2203trrl_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203trrl.values = true := by
  decide +kernel
theorem c2203trrr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203trrr.values = true := by
  decide +kernel
theorem c2203trr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719598757947) c2203trrl c2203trrr (by decide +kernel) c2203trrl_closed c2203trrr_closed
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719600331202) c2203trl c2203trr (by decide +kernel) c2203trl_closed c2203trr_closed
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 2) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665490081201) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 22232167297
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc43313cc40f13330fcc00c0c0c3c30c31
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fc00f3030fc80ce0f3b0c3
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 22360167297
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc80f133c4ff13330fcc00c0c0c3c30331
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 22488167297
noncomputable def c2206tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22c8d57262c3b2325c98b22c8c97262c3b2355c98b0003c96e614000000006000038003614000e95b9850ec8800962c
noncomputable def c2206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf55c96c4ec8c9725b18b2325c96c400380095b10000000ca04000256e281000125b8a04003c9725b1
noncomputable def c2206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390283605548) c2206tll c2206tlr
noncomputable def c2206trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19162e4b946000004adc780002e4b71e01d8b92e51800000653828b2355c96c4ec880155b18b2200556c40002dc5382
noncomputable def c2206trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64580002b5d9162e4b8cb64580aae32c076012b8bb64580aae518076000048f64580002a9c0762e4b8bb
noncomputable def c2206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31678183750) c2206trl c2206trr
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015983580593) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x56ab9497292dc95b8155ae4b025600240018000), (unpackWindows 6 3 5 0x22c89d91645803b00038000), c2206t⟩
theorem c2206tll_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tll.values = true := by
  decide +kernel
theorem c2206tlr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tlr.values = true := by
  decide +kernel
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390283605548) c2206tll c2206tlr (by decide +kernel) c2206tll_closed c2206tlr_closed
theorem c2206trl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206trl.values = true := by
  decide +kernel
theorem c2206trr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206trr.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31678183750) c2206trl c2206trr (by decide +kernel) c2206trl_closed c2206trr_closed
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015983580593) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 22872167297
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f133c4ff13330fcc00c0c0c3c30331
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f30f3b033cccf3f3
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 23000167297
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f233c43f13fc4fcc0cc4f0c00c0c0c33300f1
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 21787375297
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4fcc03c4cf10330ccc00c0cf03fc03cc
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0f3803f0f343320fcb03f
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 21787391297
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc0ce0cc83f20f38ff103c4cf1333003033c0ff03f303cd
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 21787399297
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc4ccc00c0cf03fc0fcc
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0cc83f20f380ff
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 21787415297
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4fcc03c4ff000c033033c0ccc
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fc3ce0f343320fcb03f
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 21787431297
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83cd0cc83ce33c4fcc03c4ff000c0cf03330ff1
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 21787455297
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd0cc83ce33c4fcc03c4ff000c0cf03330ff1
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 21787463297
noncomputable def c2215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccf0c7f3133c0ff000c0c303cc0ccc
noncomputable def c2215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7f3d03f4cfd30f7c3df3c4ff1ffc4f3d
noncomputable def c2215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2215tll c2215tlr
noncomputable def c2215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e0cc83f23ff7ffd00c800e
noncomputable def c2215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fcfce333bcce0f3bfce
noncomputable def c2215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2215trl c2215trr
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215tll_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tll.values = true := by
  decide +kernel
theorem c2215tlr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tlr.values = true := by
  decide +kernel
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2215tll c2215tlr (by decide +kernel) c2215tll_closed c2215tlr_closed
theorem c2215trl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trl.values = true := by
  decide +kernel
theorem c2215trr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trr.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2215trl c2215trr (by decide +kernel) c2215trl_closed c2215trr_closed
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 21787471297
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd00c8ff103c4cf103f4ff03330f3000c0c3033c0fcc
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f3b03fccfcf0e3338c0e0fc800e0c383ce
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 21787479297
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4ccc00c0cf03fc0fcc
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0cc83f20f3b0ff
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 21787495297
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4fcc03c4ff000c0cf00fc0ccc
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3f23fc43fd0cc83ce
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 21787503297
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3f20ff43320f383f103c4cf1333003033c0ff03f30ff1
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 21787511297
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd0cc83ce33c4fcc03c4ff000c0cf03330ff1
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 21854567297
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0f38ff10fc830333c4fcc03c43f000c00f033303f1
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 21918567297
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3030fc83cec0fccf10fc4fcc00c0ccc03c4ff1
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 21982567297
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc03ce03c0c30f1000c030cc003c403f2
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 22046567297
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce0fc4ff10fc80f100c0ccc3f30cf1
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f030c3c300fc0ff
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 22174567297
noncomputable def c2225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f0f38303ccfccf13fc4fcc00c0ccc03c43f2
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2225t⟩
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  decide +kernel
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 22238567297
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40f23cc40f133c4fcc00c4f0c00c0c0c3330c31
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33f0c0f30303383cec00f0c3
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 22366567297
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc0030c0f33f0fc8cf13fc4fcc00c0ccc03c43ce
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 22558567297
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0f38333c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 22622567297
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c430f13c3c40cf10f330fccc000c030cc3c33000f1
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cffc03f03cfccf3f0cf380f3300fc833f200f38c03f
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 22814567297
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0ccc3f20f3b03f0fc40f133c4ccc00c00f03f30ff1
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 22878567297
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f0f38333ccfccf13fc4fcc00c0ccc03c43f2
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 22942567297
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1033c83cf10c3c40cf13cfc4f3cc3ff3030cc000c03f0c0f33000f1
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fff3fffc0ff03cfccf3ff33fcc3f333fcc3fce0ffc803ce03cccc03f
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 23006567297
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcc33303cf03f0fc8cf13fc4fcc00c0ccc03c43ce
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 21796967297
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc83fe03c40303330cf1
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 21800191297
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0337cf130370cdc3c4c3103c4ccc00c0c30f330cf1
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0ff3fec3f83fe3ff803ec0f8ff20fcb3f2ffc80fe
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 21800199297
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3f20ff8cf100c0ccc03c4ccd
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 21800231297
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0fc833e0ff8cf100c0ccc03c4ccd
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 21800239297
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc3fec0fc33f33c4ccd00c0ccc03c43f2
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 21800263297
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcffefffbcfe0fc8cfe0ff8cfdf3c7c3d03c40303333c3133c7cfd
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 21800271297
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c3c3033300f1
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff8ffefff8cfef0c83f2f0fbcfe
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 21800279297
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc83fec0fccf100c0ccc03c4cfd
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 21800295297
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf10fc4fcc00c0ccc0f300f1
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3ff43f20ff80ff
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 21800303297
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd3ff43fe3fc4cf10fc4fcc00c0ccc03c4cfd
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 21800311297
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3f20ff8cf100c0ccc03c4cfd
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 21800319297
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff0ff8ffd0fcb03f3fc4cf10fc4fcc00c0ccc03c4cfd
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 21803391297
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f3c4ccdf3340f1c3c4ccc00c3c30f330cf1
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03f0ffb3fe3ffbc3e33fbff2cfc8ff2c0fbcfe
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 21803399297
noncomputable def c2247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c3c303330cf1
noncomputable def c2247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefffbcfe0fcbc3e33f83fe
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2247t⟩
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tl.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tr.values = true := by
  decide +kernel
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 21803463297
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c3c3033300f1
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff8ffefff8cfef0c83f2f0fbcfe
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 21803471297
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7cf133f40f100c3c303330cf1
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefffbcfe0fcbc3e33f83fe
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 21803479297
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4cfdf3f40f100c3c303330cf1
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffec0fc3fef0f8cfef3f8ffe
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 21803495297
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff133f43f133c7cf13fc4fccff30ccc00c3c300f300f1
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0fffffb03fc3ffcfe0ffbc3ef0c83f233f8ffe
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 21803503297
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7ff10fc4ff133f40f133c4ccc00c3c303f33cf1
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3ffbffec0fccfef3f83f2fff7c32f0f83fe
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 21803511297
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7cf133f40f100c3c303330cf1
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefffbcfe0fcbc3e33f83fe
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 21803519297
noncomputable def c2254tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb8ebbcc5002fbcef314003800b6b9ecd2000ea76f1e8003a9d000fbcfdae4003ef3b7140000000ca063d38000180000000006026938000180000e000dc500006f3b281
noncomputable def c2254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb800b8b6002fbcfe2d800067edb9e9f660001238000016db9e05e20003abaf1e800038200000194e0bb3eef3bccdecfa3aef336f1eef3bccdecd20000e080006765382
noncomputable def c2254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3238018137293) c2254tll c2254tlr
noncomputable def c2254trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x178e779efe01dc000163e7d9e779eee9f675de7bba3d9e779eee05e35de7bfa3d98075eee9f6601d7bbaf1eef3b9e6bc7a3aee79bb3e8ebb9e6ecfbbcee79a3d9d779eee
noncomputable def c2254trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8f679de77de7d9e779df78f675de77de7d9d779df705e39de77dc0776779fef05e201d77dc0006779ddf9f6601d769c0005779ddf01dd5de7fbc178d779df7
noncomputable def c2254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2463566880167) c2254trl c2254trr
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4071226358230) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6f3fde763aef3bcd77900ea002c0018000), (unpackWindows 9 3 5 0x767dbc7a005e7d9c7b305e3d9a40038000), c2254t⟩
theorem c2254tll_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tll.values = true := by
  decide +kernel
theorem c2254tlr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tlr.values = true := by
  decide +kernel
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3238018137293) c2254tll c2254tlr (by decide +kernel) c2254tll_closed c2254tlr_closed
theorem c2254trl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254trl.values = true := by
  decide +kernel
theorem c2254trr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254trr.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2463566880167) c2254trl c2254trr (by decide +kernel) c2254trl_closed c2254trr_closed
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4071226358230) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 21806575297
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f33fc3f20ff803f03c4cf100c00cc33303cd
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 21806599297
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf343f13fc40f100c0ccc3f30cf1
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff0ffb03f03fccff
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 21806615297
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff33f0ffb03fc3fc3cd33c4ff13f300300cc0ccc03c43f2
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 21806631297
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4ccc00c0cf03fc0fcc
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0cc83f20ffb0ff
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 21806655297
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc83fec0fccf100c0ccc03c43fd
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 21806663297
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfd03c4cf100c0cccf0c7cf1
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff03ff0fccff0ff8ffe0fc8cfef3fbffe
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 21806679297
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc83fec0fccf100c0ccc03c43fd
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 21806695297
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f0fc83fec3fcff133c43f13f300300fc0ccc03c43fd
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 21806703297
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33ff3ffc0fc3f20ffb0ff3fc4cf10fc4fcc00c0ccc03c43fd
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 21806711297
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfffc3fc3fec0fccff0ff4cf13fc4fcc00c0ccc03c43f2
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 21812967297
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3fe3fc43f2c0fc0f133c4ccc00c03f03f303f1
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 21816167297
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fc83fec0fccf10fc4fcc00c0ccc03c4ff1
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 21819367297
noncomputable def c2267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc3f20ffb03f03c4cf100c0ccc3f30ff1
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2267t⟩
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  decide +kernel
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 21886567297
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43cc00c00cc3330fcc
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0ff83c300fc0ff
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 22014567297
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3c303f83fec0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 22078567297
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fc3fe0f0c0ff3fc4cf10fc4fcc00c0ccc03c43f2
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 22206567297
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3fe0f0f33f3fc40f133c4ccc00c03303f303f2
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 22270567297
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40f23cc40f133c4fcc30c4f0c00c0c0c3330331
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fcc0f0c303f83fec00c3c3
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 22398567297
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0f0c0030c0f03f0fc8cf13fc4fcc00c0ccc03c43fe
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 22526567297
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 22654567297
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc3f30ff8ffec0fc3f20fc4ff103c40303330fcc33c4cfe
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 22846567297
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc3f20ffb03f0fc40f133c4ccc00c03f03f30ff1
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 22910567297
noncomputable def c2277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30fc83fec0fccf10fc4fcc00c0ccc03c4ff1
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2277t⟩
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  decide +kernel
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 22974567297
noncomputable def c2278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2278t⟩
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  decide +kernel
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 23038567297
noncomputable def c2279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2279t⟩
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  decide +kernel
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 23105767297
noncomputable def c2280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f03f3fc83f2cfcbff233c80f1c3c4ccc00c3c0cf333cf2
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2280t⟩
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  decide +kernel
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 23169767297
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c40f1c3c4ccc00c0c0cf033ccc
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c00f3f233cbcf20fc8ff2
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 23233775297
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf030ccc00c0c300033ccc
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8003c00f3f233cbcf20fc8ff2
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 23233783297
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd033403103c70f1f030ccc00c0c303033ccc
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0ff3f23fcbff233cbcf200c80f2c3c83f2
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 23233799297
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00c80f1c3c40cdf030ccc00c0c303033ccc
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff2c00c03f0fcb3f2c3c8cf2f3c8ff2
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 23233839297
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f2c3c40cdc334cccf330c0c00c0c30f0300f1
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0f03f0c0f3033c0cff2ffc83f233cbcf2cfcb003
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 23233855297
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300f1c3c7c0c00c0c303030ccc
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f200c8cf2f3cb3f2
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 23233903297
noncomputable def c2287tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf30f0ccfc33033ccfc03030cc000c030303c03330cc
noncomputable def c2287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2003f700fdc00cb03f1003c700f100fc7c3f1
noncomputable def c2287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2287tll c2287tlr
noncomputable def c2287trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f20cfcb33f23cfcb03f23c3cbf0f200fcbc3f2
noncomputable def c2287trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff300ffc03f303fffff2c3fcbcff23ffcbc003
noncomputable def c2287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2287trl c2287trr
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2287t⟩
theorem c2287tll_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tll.values = true := by
  decide +kernel
theorem c2287tlr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tlr.values = true := by
  decide +kernel
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2287tll c2287tlr (by decide +kernel) c2287tll_closed c2287tlr_closed
theorem c2287trl_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287trl.values = true := by
  decide +kernel
theorem c2287trr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287trr.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2287trl c2287trr (by decide +kernel) c2287trl_closed c2287trr_closed
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 23233911297
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c30f033ccc
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c00f3f233cbcf20fc8ff2
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 23425783297
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d03370f100c40f10037c0c3333c3000c0c303033ccc
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03fcfc8ff2ffc8cf2f3c80f23337ccdc3c83f2
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 23425799297
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ccc03c4c0c00c0c30f0c3c0c
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff00300ffcf2f3340f233c83f2
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 23425815297
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33300f10c30f0cfc30f30fcc3c3000c0c300cc3c0c
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccff303030f0c3f3c83f23337ccd33cb003
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 23425823297
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d03c400d00c7f0c3330331f033f303033c3000c0c303cc0f0c
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc30f03fc00fcf20fcb30303c8ccdf337f0d0c34f0d0334cf2
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 23425839297
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33430cd033343ccc3cc3030cc003c4fc0c3ccc0f00c3f0c000303c0c00c300ccc0330c
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f330fc033ff330fc0c33330cc03ff0c0fcc0300c0c03f2033c83cf2f000cc0c3
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 23425855297
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f0fcb00333c8cfdf3f7cf203c7c0c3333c3000c0c3030300fd
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 23425895297
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f103f7fcc0f30fcc03c7c0c3333c3000c0c300fc3ccc
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcff2ffcbcf2f3f4cf20fcb003
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 23425903297
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfdff300f10fc4cccf333c3000c0c30f030fcc
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffffcb003c0ffcf20fcbffd0ff4ffd33c8ff2
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 23508967297
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf31fcc7c313330c310cc430c3c30c0c00c0330f033f0c
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccfc0c3c00f303c30c0ce333bcf203c8cf20fcbcce
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 23518567297
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c8cf2fcc7c313cc40f100c7f0c3333c0c00c0c0c3c30c31
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fc30f03fccff0030c0ccce0fc80cef33b303
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 23540967297
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133cbc31ff30c3103c7ccc0f33c0c00c03f03330fcc
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fccfef3fbff20fc8ff203fb003
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 23550567297
noncomputable def c2300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30f0c00c0c0cf033f0c
noncomputable def c2300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c8cf2f3cbf31f0c43313cc40f1
noncomputable def c2300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2300tll c2300tlr
noncomputable def c2300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33033ffbffec00fcfeffc80fe33f83fe
noncomputable def c2300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff33f0f0f3c3c0ff0ff
noncomputable def c2300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c2300trl c2300trr
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300tll_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tll.values = true := by
  decide +kernel
theorem c2300tlr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tlr.values = true := by
  decide +kernel
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2300tll c2300tlr (by decide +kernel) c2300tll_closed c2300tlr_closed
theorem c2300trl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300trl.values = true := by
  decide +kernel
theorem c2300trr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300trr.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c2300trl c2300trr (by decide +kernel) c2300trl_closed c2300trr_closed
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 23553815297
noncomputable def c2301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0ffc3c0cfcc0cf000c3c300cc3cf0
noncomputable def c2301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cd3f33fccfc30cccf3300f1
noncomputable def c2301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2301tll c2301tlr
noncomputable def c2301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbcf20fc8ff23ccbf3230cbc320cc8cf2
noncomputable def c2301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fc3c3cc0c0c3c30f3c3
noncomputable def c2301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c2301trl c2301trr
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301tll_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tll.values = true := by
  decide +kernel
theorem c2301tlr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tlr.values = true := by
  decide +kernel
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2301tll c2301tlr (by decide +kernel) c2301tll_closed c2301tlr_closed
theorem c2301trl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301trl.values = true := by
  decide +kernel
theorem c2301trr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301trr.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c2301trl c2301trr (by decide +kernel) c2301trl_closed c2301trr_closed
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 23553823297
noncomputable def c2302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d3f33fcc00c4c0d
noncomputable def c2302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2302tll c2302tlr
noncomputable def c2302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbf3203c8cf230cbc32f334fcdff34f32
noncomputable def c2302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcc0f0c33fcbff2c00f3c3
noncomputable def c2302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2302trl c2302trr
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302tll_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tll.values = true := by
  decide +kernel
theorem c2302tlr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tlr.values = true := by
  decide +kernel
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2302tll c2302tlr (by decide +kernel) c2302tll_closed c2302tlr_closed
theorem c2302trl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302trl.values = true := by
  decide +kernel
theorem c2302trr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302trr.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2302trl c2302trr (by decide +kernel) c2302trl_closed c2302trr_closed
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 23553895297
noncomputable def c2303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4fccff300f13333ccc00c3c30f0303cc
noncomputable def c2303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff003c0fc0ff0fc8ff2f0c8cf2f3cbff2
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2303t⟩
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tl.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tr.values = true := by
  decide +kernel
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 23553903297
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c43f133f7ccc3f33c0c00c3c303333fcc
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffffcb003c0ffcf20fcbc32fff4c3233c8ff2
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 23636967297
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce0fc80ce33c80f103cbcf2fc3030c3c30c0c00c0330f030ccc
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f30ffc3f00fc0c3c30f03f3c0c303cc0cc03000f003f00ff03
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 23640167297
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00300fc800ce0c3c800f1003c80cf20c330fc0c0cc30f00c000c0300c0f0300331
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc3f0c0fc0c3f000fc33033030cc03f30c0c3c033f00ccc030c00cf003f300fc303
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 23668967297
noncomputable def c2307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf20fc7fcc03c40f20f30cccf330c0c00c03f0f030fcc
noncomputable def c2307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3fff0ff03f30fc0fff00f003300ccfeffc80fef3f803f
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  decide +kernel
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 23745815297
noncomputable def c2308tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xefd3e4500038003914000e3d3e452aaa800050c00000000602aa480001808f1200006023ca800050c
noncomputable def c2308tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e201eb8d23cae9fa7a801e200038d2aaae9fa7a8aaaa01e9ea016a807a7a88f2a01e9ea016ae9fa7a8
noncomputable def c2308tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111119132) c2308tlll c2308tllr
noncomputable def c2308tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e201e9fc23cae9fa53c0001a7e9f62aaae9fa53caaaa01e94f016a807a53c8f2a01e94f016ae9fa53c
noncomputable def c2308tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xefd3f114f1e0003d25000e3d3f116d550003d250000000ca040003f4f2815554000f4979550003d25
noncomputable def c2308tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32457598960) c2308tlrl c2308tlrr
noncomputable def c2308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32457600564) c2308tll c2308tlr
noncomputable def c2308trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cfd3f556d553f4fd55e554fd3f554f1e0f4fd55b5543d3f5579550f4fd55002c3d3f5555553f4fd55
noncomputable def c2308trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c78000120d5550000483e554000120c0038f4d8ca00000194e0800069e5382000e0036328003bf4d8ca
noncomputable def c2308trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038911602005) c2308trll c2308trlr
noncomputable def c2308trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c78fd3ebaed553f4faebe554fd3ebacf1e0f4faebb5543d3ebaf9550f4faeb5554fd3ebacf1e0003aebb554000ebaf9550003aeb002cfd3eb8c079007a6bf01e5a7e9afc00b0f4fae35554000ebad5550f4faeb
noncomputable def c2308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32480691855) c2308trl c2308trr
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465942080853) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x34fd007a7e9e3d3c0018000), (unpackWindows 11 3 5 0x78f000b479505ab5554078f2aab554aaa80038000), c2308t⟩
theorem c2308tlll_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tlll.values = true := by
  decide +kernel
theorem c2308tllr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tllr.values = true := by
  decide +kernel
theorem c2308tll_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111119132) c2308tlll c2308tllr (by decide +kernel) c2308tlll_closed c2308tllr_closed
theorem c2308tlrl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tlrl.values = true := by
  decide +kernel
theorem c2308tlrr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tlrr.values = true := by
  decide +kernel
theorem c2308tlr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32457598960) c2308tlrl c2308tlrr (by decide +kernel) c2308tlrl_closed c2308tlrr_closed
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32457600564) c2308tll c2308tlr (by decide +kernel) c2308tll_closed c2308tlr_closed
theorem c2308trll_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308trll.values = true := by
  decide +kernel
theorem c2308trlr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308trlr.values = true := by
  decide +kernel
theorem c2308trl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038911602005) c2308trll c2308trlr (by decide +kernel) c2308trll_closed c2308trlr_closed
theorem c2308trr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308trr.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32480691855) c2308trl c2308trr (by decide +kernel) c2308trl_closed c2308trr_closed
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465942080853) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 23745895297
noncomputable def c2309tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3030cc3c333f0ccfcfc0f00c000c330303cfc3f00c
noncomputable def c2309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff7c0fd0fff4fffd3ff33ffccfcf300fcc0ff3000f1
noncomputable def c2309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2309tll c2309tlr
noncomputable def c2309trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc80ff20ffc8fff20cfc8f3f23c3cbf0f200fcbf3f2
noncomputable def c2309trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03ff300ffc03f303fcc3ff
noncomputable def c2309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c2309trl c2309trr
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2309t⟩
theorem c2309tll_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tll.values = true := by
  decide +kernel
theorem c2309tlr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tlr.values = true := by
  decide +kernel
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2309tll c2309tlr (by decide +kernel) c2309tll_closed c2309tlr_closed
theorem c2309trl_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309trl.values = true := by
  decide +kernel
theorem c2309trr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309trr.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c2309trl c2309trr (by decide +kernel) c2309trl_closed c2309trr_closed
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 23745911297
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c30f033ccc
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c0cf3f233cbcf20fc8ff2
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 23745919297
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb0f103f70fd3333ccc00c0c30f0300f1
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3f33fcfff3ffcb0330fcb3f23fc83f3
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 23812967297
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf230c40f1c3c4ccc00c000cf033ccc
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc338033c0cfff20fcb3f23fc80ce
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 23822567297
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80f1c3c40f23333ccc00c0c0cf030c31
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff0cec0cc03f3fcbff2f3c83f2cfc80ce
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 23838567297
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194e080005f1591e00138adef84004d6f7be100137bdef84000000328100137c56f240768000d2c0000000060000380038146e920000a04ed78005be1
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe5be2adc07680b87eb00015be120c0005ef848301e0000163c003800b6c23b74000120c0005ef7c2600018adf09800056f7c2601da02df0f800062b2483
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021396933670) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x16f8bdef5bdf15b80b7be2a00140018000), (unpackWindows 4 3 5 0x3b7403b40038000), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021396933670) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 23844967297
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf230c40f1c3c4ccc00c0c0cf033ccc
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fec0cfff20fcb3f23fc80fe
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 23854567297
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c70f133cbccc00c3c0c3330c31
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff033c0fc0fecfc8ff2ffcb0fe
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 23867367297
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f1c3c7ccc00c3c0c3330c31
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fec0cfff20fcb3f23fc80fe
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 23873775297
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccdf030ccc00c3c30c033ccc
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8033c0cf3f233cbcf20fc8ff2
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 23873783297
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d333403103c70f1f030ccc00c3c303033ccc
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ff3f23fcbff233cbcf230c80f2c3c83f2
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 23873799297
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334ccc00c3c30f033ccc
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c0cf3f233cbcf20fc8ff2
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 23873855297
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4ccc00c3c30f033ccc
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c0cf3f233cbcf20fc8ff2
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 23873895297
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfd3f33fcc03c7ccc0f33c0c00c3c3033333cc
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffff2c0cf03f0fcb3f230c8cf2f3c8ff2
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 23873919297
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c830f2cc3cb30fd003c430fdcc0c833cc3c333f0ccfc03000303c0c0f00c0c333f3cc
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fff03fc03fff00ffc033300fcc0ff3ffcbf3f203fcb33f200fc833f23cfcbfff2
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 23937767297
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc33f0cfff2cfc8ff2c0cfcf2c3c4cf2f330030f030ccc03c43f2
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 24065775297
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf340f13333cccc3c7c0c0333cf000c0cf030330cc
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f3fcbff2c0cfcf20fcb0f2ff340f233cb3f2
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 24065783297
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3370f100c40f10037c0c3333cf000c0cf03033ccc
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcff20fcb3f2ffcb0f233cbfcdcf34fcd03cbcf2
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 24065799297
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3300f10f37c0c00c0cf0f3c0ccc
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcff233cbcf20fcbff2
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 24065815297
noncomputable def c2328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf030ff0ffc3cf000c033033c03f0
noncomputable def c2328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7fcc03c7ccc3c33f0c3330fcc
noncomputable def c2328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2328tll c2328tlr
noncomputable def c2328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccff2ffcbcf23f37fcd33c83f2
noncomputable def c2328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3f303cf0f30fcf03f
noncomputable def c2328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2328trl c2328trr
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328tll_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tll.values = true := by
  decide +kernel
theorem c2328tlr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tlr.values = true := by
  decide +kernel
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2328tll c2328tlr (by decide +kernel) c2328tll_closed c2328tlr_closed
theorem c2328trl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328trl.values = true := by
  decide +kernel
theorem c2328trr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328trr.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2328trl c2328trr (by decide +kernel) c2328trl_closed c2328trr_closed
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 24065823297
noncomputable def c2329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30ff000c0cf0f3c3ff0
noncomputable def c2329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c400d3034031f330fccff30331
noncomputable def c2329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2329tll c2329tlr
noncomputable def c2329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c8cf2f3c8fcd3c37f0d0f37fcd
noncomputable def c2329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f3ffcb033cccf3f3
noncomputable def c2329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2329trl c2329trr
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329tll_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tll.values = true := by
  decide +kernel
theorem c2329tlr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tlr.values = true := by
  decide +kernel
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2329tll c2329tlr (by decide +kernel) c2329tll_closed c2329tlr_closed
theorem c2329trl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329trl.values = true := by
  decide +kernel
theorem c2329trr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329trr.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2329trl c2329trr (by decide +kernel) c2329trl_closed c2329trr_closed
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 24065855297
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f0fcb03333c8ffdfff7cf203c4cccf333cf000c0cf0f0303fd
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 24065895297
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10ff7fcc0f30fcc03c7c0c3333cf000c0cf00fc3ccc
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcff2ffcbcf2fff4cf20fcb033
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
