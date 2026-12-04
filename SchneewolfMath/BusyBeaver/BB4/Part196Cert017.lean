import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1416M : Machine 4 := unpackMachine4 4709463217
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c80cdc33703203c70f100c0c3000c400d
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33303cccfffcb03e0fcb3f23fc8c33
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 4773463217
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80cdc33703203c70f100c0c3000c400d
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33303cccfffcb03e0fcb3f23fc8c33
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 4965463217
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80cdc33703203c70f100c0c3000c400d
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333fff20fcb3f23fcb03e
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 5093463217
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80cdc33703203c70f100c0c3000c400d
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc0f033f0cf00fb03ecfc8ff2ffc8c33
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 3877471217
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00f8ff2ffcb03e0fc80cdc3340f100c0c30c3c73f2
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 4005479217
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb0cd00cb03203c70f100c0c30c0c40cd
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00ff03cccfffcb03e0fcb3f23fc8c03
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 4069479217
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0cd00cb0f100c0c3003c40cd
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c00f333f03ecfc8ff2ffc8c03
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 4133479217
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3340320fcb0f100c0c3003c40cd
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c00f333f003ffcb03e000cc03
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 4325479217
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f200c80cdc33703200340f1c3c403100c0c30c0c700d
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f300c00ff03fff2c0fb3f2f3c83f23fc8003
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 4389479217
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0cd00cb0f100c0c3003c40cd
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c00f333f03e3fcbff200f8c03
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 4453479217
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0cd00cb0f100c0c3003c40cd
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cc033fcbff2c0f800f
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 4581479217
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf003f00f333f03ecfc8ff2ffc8c33
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 4709479217
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c334032f0cb0f100c0c3003c40cd
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c00f333cc333fcbff2c0fbc33
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 4773479217
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0cd00cb0f100c0c3003c40cd
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c00f333cc333fcbff2c0fbc33
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 4965479217
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c00f333f03e3fcbff230cc3f2c334032c3c403030c00f103373f2
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 5093479217
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3340320fcb0f100c0c3003c40cd
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc33ffc803ec0f800f
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 3877495217
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c73cf0ccfc33ff00ccc03f30000c3303000cc330f0
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc33e33cf830cf33f3403f2303340ccd30f34c03e
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 3877503237
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c433f1cccc733cc0ccc400f130330330cccc30c0f0000c33030c003033cc
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33f0ffe333f80ffe33ff8c03e033fb03f23033403f230fcb0cfe
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x330ccc00), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 3877503257
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cdf0334c0f1fccc400f1f03c7f30c0ccc4330c000c330303cc30f331
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3f3fbfcfe0c33fc03e033fbf3f20cfc8f3f2300f83cfe
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 3877503337
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c0ccc40c0cccfc33ff00cc333f30cc3c33c30000c33030cccc33cf0
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33ccf3e330f8c33e033f8cfcd00fc8cccd003c4c0cd30f34c03e
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 3877503537
noncomputable def c1436tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x49529644d6cf0749544d6df2854a3df59134d1528f0dc44d3400001c45b0c0001d259135b240000000000c0074890000030000001645b0c0001d271135b24
noncomputable def c1436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x45b0c50100065b7d64610001900371184000000003140474897d644d6c0001d135b7d2000007d645b640000037116d9074890dc44d6c
noncomputable def c1436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 322476631612220) c1436tll c1436tlr
noncomputable def c1436trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x749645b243800006c31470200001f5851c0801d20000090e0001c00dc852401d235b7d65500000d6df587401d20000dc250001db7d68524000000314702
noncomputable def c1436trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x749544d6ca7f0001c0003485c000745b0d2170001db7d6485d254a59134f6e00001f5a1647800000dc8591e00748d6df5569254a71134f6e
noncomputable def c1436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2003352078606) c1436trl c1436trr
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1844806913) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xd6df00371c45b5916d135b6df5837117d645c44d5913516c30000c0000), (unpackWindows 5 3 6 0x749500749254a0001c0000), c1436t⟩
theorem c1436tll_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tll.values = true := by
  decide +kernel
theorem c1436tlr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tlr.values = true := by
  decide +kernel
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 322476631612220) c1436tll c1436tlr (by decide +kernel) c1436tll_closed c1436tlr_closed
theorem c1436trl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436trl.values = true := by
  decide +kernel
theorem c1436trr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436trr.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2003352078606) c1436trl c1436trr (by decide +kernel) c1436trl_closed c1436trr_closed
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1844806913) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 3877503577
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c03f2300f80cfe0ccc400f1000c330300ccf0c0cd
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 3877503597
noncomputable def c1438tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e0000f094f0a8078ea9fc2e01e1fd000000032818554000f0961a680039e0002e01e1fd0f04800018000000000602aa48000180069a000e780f0b80787f4
noncomputable def c1438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x85540001238078000048effe039e3ba4000006538200013c74e080000e78ee901e039e3ba7f0d0073c35003401cf0d4f0d0073c35000e01e3b04ff80e78ee9
noncomputable def c1438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4332146101929) c1438tll c1438tlr
noncomputable def c1438trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e001ceb88ff80073ae201e03c76f58ff80f1dbd6ffe03c76f5807fcf1dfc23fff3c77f0bf0d00786be003401e1af8f0d00786be000f3c77f0bfffcf1dfc2
noncomputable def c1438trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfff8e78877fffe39e21dfff80f0fd5f000e39e21dc07f8e7887700003c3f57c0780f0fd5f000e000e05cf0a800354ffc2a000d53cff80f0fd5f
noncomputable def c1438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4395899501282) c1438trl c1438trr
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15850398) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7800f001cc0018000), (unpackWindows 14 3 5 0x3fff9fff01fff868f0d001afc2a7857ff81ff001e10aa80038000), c1438t⟩
theorem c1438tll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tll.values = true := by
  decide +kernel
theorem c1438tlr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlr.values = true := by
  decide +kernel
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4332146101929) c1438tll c1438tlr (by decide +kernel) c1438tll_closed c1438tlr_closed
theorem c1438trl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trl.values = true := by
  decide +kernel
theorem c1438trr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trr.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4395899501282) c1438trl c1438trr (by decide +kernel) c1438trl_closed c1438trr_closed
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15850398) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 4005511217
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32f0cb03230c833203370f1c03703100c0c3003c70cd
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30fc03330fc0fc0f8ff2ffc83f233cbcf2cfc8c03
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 4069511217
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c334332cccb0f100c0c3003c40cd
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333fff20fcb3f23fcb03e
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 4133511217
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc83f20ccb3323cc80cdc3340f100c0c30c3c4032
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30f00f000f0033fcbff2c0f8c03
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 4325511217
noncomputable def c1442tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0cffc33f30cc3c33cf00ccc33330000c33030cf0c03f30
noncomputable def c1442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f340ccd33334c3cd0cc343f0d000340c0d00c34c0cd
noncomputable def c1442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1442tll c1442tlr
noncomputable def c1442trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3e0c00c0c3e330f8c33e0fcc803f2030c803320ccc8c03e
noncomputable def c1442trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cf3c33ff0c30cf3c30c3cc30cc0c3f030c30cfcc3
noncomputable def c1442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c1442trl c1442trr
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1442t⟩
theorem c1442tll_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tll.values = true := by
  decide +kernel
theorem c1442tlr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tlr.values = true := by
  decide +kernel
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1442tll c1442tlr (by decide +kernel) c1442tll_closed c1442tlr_closed
theorem c1442trl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442trl.values = true := by
  decide +kernel
theorem c1442trr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442trr.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c1442trl c1442trr (by decide +kernel) c1442trl_closed c1442trr_closed
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 4389511217
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd003c4c0cd0cf3433f0000c330303c3c03ff0
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3c30c33c30ff0c333e03cc803f2300f80f3e
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 4453511217
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f23cc8332cccbf3200c80cdc3340f100c0c30c3c7032
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffc3cccfcc3cc0f0c3cf0f003ccc3f30f03e3fcbff2300f00f
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 4645511217
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf34f3cd3033400f1fc034f0cd0ffc033f03cfc3f030000c330303c3c0fff0
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc30cf3c3cc0f3e0fcf833f33c0f803f2300f833320ff34ffcd03cc8333e
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 4773511217
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb0320ccb332c3c40cd00c0c3003c70cd
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3cfc0fc0f8c33cfc8ff2ffcbc33
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 4965511217
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f34c0cd0cf343ff0000c330300cfc000f1
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c33f30ffcc0f3e03cc803f2300f8f0f3
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 4005519217
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0cd0fcb0f100c0c3003c40cd
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff03333f303ffcb03e0c0cf03
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 4069519217
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb03203cb0f2c3c40cd00c0c3003c70cd
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff03303cccf0c0f303ffcb03e300cf03
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 4133519217
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcb03e0fcb3f23fc80cdc3340f100c0c30c3c4032
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0c3c30c00fcc0cf03c00cc030c0ff03
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 4325519217
noncomputable def c1451tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4000dccfc33ff0000c73f30cc3c33c30000c33030cccc33cf0
noncomputable def c1451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3230cc8c3cd33f34c03233c34c0cd03034cc0d30c34cccd
noncomputable def c1451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1451tll c1451tlr
noncomputable def c1451trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03cf00c00030c00f3003330f8c33e003c803f2300f8cf3e
noncomputable def c1451trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33f3fc30c03c3c0fcc30f3cc3ccc0c3f03cfc0f33c3
noncomputable def c1451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c1451trl c1451trr
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1451t⟩
theorem c1451tll_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tll.values = true := by
  decide +kernel
theorem c1451tlr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tlr.values = true := by
  decide +kernel
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1451tll c1451tlr (by decide +kernel) c1451tll_closed c1451tlr_closed
theorem c1451trl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451trl.values = true := by
  decide +kernel
theorem c1451trr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451trr.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c1451trl c1451trr (by decide +kernel) c1451trl_closed c1451trr_closed
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 4389519217
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334c3cdcffc000f13033730f0cf3c03330000c330300fcc333f0
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33c03030cc0c3f03030f8c33e030c803f2300f8cf3e
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 4453519217
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03ec0fc8c3f2003c80332c0cc803f2c00c8c0cd000c800f1000c33030c03c4c032
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cfc0c3c30cf3303c0c0fc303c030f3003c000fc003f3303cc00c33030c30c300f
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 4581519217
noncomputable def c1454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0c33c03f2300f83333003c4c0cd000c330303c3c033cd
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1454t⟩
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  decide +kernel
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 4709519217
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f0c8cf2f3c80cdc3340f100c0c30c3c7032
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cf33fccfc0ff0cc333ffcb03e30cf333
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 4773519217
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0320fcb3f2c3c40cd00c0c3003c70cd
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3cfc0fccccf3330cfc330ccff33
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 4965519217
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400f1033c4c0cdcf3c333f0000c33030cc3c33ff0
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c33330fccc30cf30cf8cf3e33f3403f2300f80333
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 5093519217
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd00f34c3cd003c43ff0cffc0c0cd0cfc03cf0cf3c030f0000c33030cc3c333f0
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0c33c0ccf00fcc3f33033cc0ff30cccc0f3e33cf8033e00fc8c03e30cf80f33
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 3877535237
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40fd03c70f133c4c0c3330c3000c3030c033ccc
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3fe3ffbffeffcb03e0fcb3f23fc83fe
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 3877535337
noncomputable def c1460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c33c000cc033c3000c303030c0f30
noncomputable def c1460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f3300f1c3c7f0c0c3330c3c30ccc
noncomputable def c1460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1460tll c1460tlr
noncomputable def c1460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2cff43f2cfcbcfd03f70fd33f43fd
noncomputable def c1460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333f3fec0fb33e0ff8ffe
noncomputable def c1460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1460trl c1460trr
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1460t⟩
theorem c1460tll_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tll.values = true := by
  decide +kernel
theorem c1460tlr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tlr.values = true := by
  decide +kernel
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1460tll c1460tlr (by decide +kernel) c1460tll_closed c1460tlr_closed
theorem c1460trl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460trl.values = true := by
  decide +kernel
theorem c1460trr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460trr.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1460trl c1460trr (by decide +kernel) c1460trl_closed c1460trr_closed
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 3877535357
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f03e333cff20fcb3f2ffc80fd00f703d03c403030c0c0cc3c70fd
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 3877535377
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc0f8ccfffcb3f23fc803ec3f70f103f4c0c00c0c3003c43f2
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 3877535437
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4c3c00c0c30f0c3c3c
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f03e333cff2f3f43f2cfcbff2
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 3877535457
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7c3c00c0c3030f3c31
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333f03ecfc8ff2ffc8cfe
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 3877535537
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd03f70fd0ff7ffd
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 3877535557
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcb03ec3f70f103f4c3c00c0c3003c43f2
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 3877535577
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0fe333f03e3fcbff203f83f203f70fd03c403030c0c3cc3c73f2
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 3877535597
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f40f100c0c3030f30f1
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f03e3fcbff200f80cf
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 3877543237
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f40fd33c40f1c3c7cf1f333c0c3330c3000c3030c033c31
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cffe0ffb3fefffb03e33f8ff20fcb3f2ffcbcfe
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 3877543337
noncomputable def c1470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c3000cc030c0cf0c0f3000c303030c0cf0
noncomputable def c1470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f40f1c3c4cf1f333c313c33f0c3333f31
noncomputable def c1470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1470tll c1470tlr
noncomputable def c1470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc83fdcff43f2c3f4cfd3cf7f3d03f7cfd
noncomputable def c1470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cffefff8ccff3f83fec0fb33e33fb3fe
noncomputable def c1470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1470trl c1470trr
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1470t⟩
theorem c1470tll_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tll.values = true := by
  decide +kernel
theorem c1470tlr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tlr.values = true := by
  decide +kernel
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1470tll c1470tlr (by decide +kernel) c1470tll_closed c1470tlr_closed
theorem c1470trl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470trl.values = true := by
  decide +kernel
theorem c1470trr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470trr.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1470trl c1470trr (by decide +kernel) c1470trl_closed c1470trr_closed
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 3877543357
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c0c30f0300f1
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33fbcfe333fff20fcb3f23fcb03e
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 3877543377
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c3103c7c3000c0c30f0330f1
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc3e33fbcfeffcb03e0fcb3f23fc8c3e
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 3877543437
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f130f7c3df0f3c3100c0c30f0c00f1
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccf3fcbff2f3f43f2cfcb03e
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 3877543457
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7c3100c0c30f0f00f1
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333f03ecfc8ff2ffc8cfe
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 3877543537
noncomputable def c1475tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcf0f00fcc3f0ff0ffc03f000c0c30cfc0c3c
noncomputable def c1475tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f43f1cfc4ff1f0c40f1cff0ffcfff30f1
noncomputable def c1475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1475tll c1475tlr
noncomputable def c1475trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2fff43f2cfc83fdcff4cfd03f70fdf3f4ffd
noncomputable def c1475trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fffe333fccf0ffb3fec3f8cfef3f8ffe
noncomputable def c1475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1475trl c1475trr
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1475t⟩
theorem c1475tll_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tll.values = true := by
  decide +kernel
theorem c1475tlr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tlr.values = true := by
  decide +kernel
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1475tll c1475tlr (by decide +kernel) c1475tll_closed c1475tlr_closed
theorem c1475trl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475trl.values = true := by
  decide +kernel
theorem c1475trr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475trr.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1475trl c1475trr (by decide +kernel) c1475trl_closed c1475trr_closed
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 3877543557
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4c3df0f40fdf0c40f100c0c30f0f30f1
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccf3fcbff2f3f43f2cfcb03e
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 3877543577
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7c3100c0c30f0f00f1
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333f03ecfc8ff2ffc8cfe
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 3877543597
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7c3100c0c30f0f00f1
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333f03ecfc8ff2ffc8cfe
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 3877551217
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0c30f0c30f1
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc3e333f03ecfc8ff2ffc8c3e
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 4005559217
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cb0fdc0c8cf203c70f100c0c30c0c40fd
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f03ecfc8ff2ffc8c03
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 4069559217
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f03e3fcbff2300c3f2c3f7032c3c403030c00f103f73f2
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 4133559217
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3f70320fcb0f100c0c3003c40fd
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f003ffcb03e000cc03
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 4325559217
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0f40fdc3f70f100c0c3003c403d
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f03ecfc8ff2ffc8c03
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 4389559217
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0fdc0cb0f100c0c3003c40fd
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f03e3fcbff200f8c03
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 4453559217
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4032c0cb0f100c0c3003c40fd
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333cc033fcbff2c0f800f
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 4581559217
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f03ecfc8ff2ffc8c33
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 4709559217
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f7032f0cb0f100c0c3003c40fd
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333cc333fcbff2c0fbc33
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 4773559217
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0fdc0cb0f100c0c3003c40fd
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333cc333fcbff2c0fbc33
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 4965559217
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f03e3fcbff230cc3f2c3f7032c3c403030c00f103f73f2
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 5093559217
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3f70320fcb0f100c0c3003c40fd
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc33ffc803ec0f8c0f
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 3877575237
noncomputable def c1491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c0333ff0003300c0fc33f000c303030c0ff0
noncomputable def c1491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1cf30fcc3333ccc0f33fcc
noncomputable def c1491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1491tll c1491tlr
noncomputable def c1491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ffdfff43f2c3f43fd3fc7ff103f73fd
noncomputable def c1491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcff8ffec0fb0fe0ffbffe
noncomputable def c1491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1491trl c1491trr
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1491t⟩
theorem c1491tll_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tll.values = true := by
  decide +kernel
theorem c1491tlr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tlr.values = true := by
  decide +kernel
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1491tll c1491tlr (by decide +kernel) c1491tll_closed c1491tlr_closed
theorem c1491trl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491trl.values = true := by
  decide +kernel
theorem c1491trr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491trr.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1491trl c1491trr (by decide +kernel) c1491trl_closed c1491trr_closed
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 3877575257
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001798ca04ee5b6a96c03b963ade130ee5b6b784c000e01d6ee0003a5b5bb800000000600ee5800018000015bcc600ee58ea96c0
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003717000f798dc5c0004c6538201dc000163807756f358e72e001d5375cb825b54dd0000dade6740770003aad01dd54b6ab40000065382
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15432093) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdadc75ba5b500eb5bcea96b6a91d53798c0018000), (unpackWindows 4 3 5 0x1dc772c0038000), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15432093) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 3877575277
noncomputable def c1493tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec4cd735b8000f35ceac0ec480735b84b9201cd6e00004eb118000000000600ec480001804b9200006000038073ab0
noncomputable def c1493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e7589d0000000ca040005623281000039d62752e48e6b74c3b1239d5d10ec4ae757444b92000dd312e4ae6b74c
noncomputable def c1493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298369295800) c1493tll c1493tlr
noncomputable def c1493trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6538201d8b9ae6958972e6b9a5725cb9ae6958970e6b9a5625c000e695c9700039a501d839ae695c970e6b9a5
noncomputable def c1493trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d623617625c01cd3598974d734d6000e000d85dc9700734ae01d80001239c97000048e01d93ac5239c974d734ae
noncomputable def c1493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71717762) c1493trl c1493trr
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675398565) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x173a8e759ae601ce758ae6b1cd7588c0018000), (unpackWindows 7 3 5 0xe4b989700ec4b9276240038000), c1493t⟩
theorem c1493tll_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tll.values = true := by
  decide +kernel
theorem c1493tlr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tlr.values = true := by
  decide +kernel
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298369295800) c1493tll c1493tlr (by decide +kernel) c1493tll_closed c1493tlr_closed
theorem c1493trl_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493trl.values = true := by
  decide +kernel
theorem c1493trr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493trr.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71717762) c1493trl c1493trr (by decide +kernel) c1493trl_closed c1493trr_closed
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675398565) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 3877575337
noncomputable def c1494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc000ccfc0cf00fc0ff03cc0330ccc0c3000c3030f0c3f30
noncomputable def c1494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f303cccf33fcc3330f0cfc3030c3033c0ccc33ccc
noncomputable def c1494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1494tll c1494tlr
noncomputable def c1494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff43f2cff7cfd0ff4ffdc3f7ff103f73f1f3c43f13fc4cfd
noncomputable def c1494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3ffbffef33f0fe0ffb03e3fcbff2ccfb3fe
noncomputable def c1494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1494trl c1494trr
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1494t⟩
theorem c1494tll_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tll.values = true := by
  decide +kernel
theorem c1494tlr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tlr.values = true := by
  decide +kernel
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1494tll c1494tlr (by decide +kernel) c1494tll_closed c1494tlr_closed
theorem c1494trl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494trl.values = true := by
  decide +kernel
theorem c1494trr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494trr.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1494trl c1494trr (by decide +kernel) c1494trl_closed c1494trr_closed
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 3877575357
noncomputable def c1495tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc00ff00f3c33cf00cfc33f300c3c33c30000c33030cccc330f0
noncomputable def c1495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc73cccccf333fccccc333f0ccffc3300ccf03330cc
noncomputable def c1495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1495tll c1495tlr
noncomputable def c1495trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f203fc8c3fd03ff4cffd303f4ccfd330f4c33d33cf403fd
noncomputable def c1495trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3ccffe0c33c3ccf303f8ccfe330f8c33e33cf8c3fe
noncomputable def c1495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1495trl c1495trr
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1495t⟩
theorem c1495tll_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tll.values = true := by
  decide +kernel
theorem c1495tlr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tlr.values = true := by
  decide +kernel
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1495tll c1495tlr (by decide +kernel) c1495tll_closed c1495tlr_closed
theorem c1495trl_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495trl.values = true := by
  decide +kernel
theorem c1495trr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495trr.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1495trl c1495trr (by decide +kernel) c1495trl_closed c1495trr_closed
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 3877575377
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40ff1ccf33300ccc3333fcc0ffc333f003fc330f0000c330300cfc33ff0
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf33ff8c0fe30ff830cf30cf80ff2300f8cffd30ff40ffd00fc8cf3e
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 3877575437
noncomputable def c1497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c1497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1497tll c1497tlr
noncomputable def c1497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbffd0fcb3f20ff73fdc3f4cfdf3f4ffd
noncomputable def c1497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcff8ffec0fb0fe0ffbffe
noncomputable def c1497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1497trl c1497trr
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1497t⟩
theorem c1497tll_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tll.values = true := by
  decide +kernel
theorem c1497tlr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tlr.values = true := by
  decide +kernel
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1497tll c1497tlr (by decide +kernel) c1497tll_closed c1497tlr_closed
theorem c1497trl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497trl.values = true := by
  decide +kernel
theorem c1497trr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497trr.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1497trl c1497trr (by decide +kernel) c1497trl_closed c1497trr_closed
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 3877575457
noncomputable def c1498tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff0c3cf0f0cfccfc0ff000c0c300fc3ff0
noncomputable def c1498tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f73f13fc7ff103c70f13ff3ffcf0c43f1
noncomputable def c1498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1498tll c1498tlr
noncomputable def c1498trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2c0f83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c1498trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcff8ffe33fbcfe0ffbffe
noncomputable def c1498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1498trl c1498trr
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1498t⟩
theorem c1498tll_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tll.values = true := by
  decide +kernel
theorem c1498tlr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tlr.values = true := by
  decide +kernel
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1498tll c1498tlr (by decide +kernel) c1498tll_closed c1498tlr_closed
theorem c1498trl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498trl.values = true := by
  decide +kernel
theorem c1498trr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498trr.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1498trl c1498trr (by decide +kernel) c1498trl_closed c1498trr_closed
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 3877575537
noncomputable def c1499tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c1499tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1499tll c1499tlr
noncomputable def c1499trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd03f70fd0ff7ffd
noncomputable def c1499trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c1499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1499trl c1499trr
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1499t⟩
theorem c1499tll_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tll.values = true := by
  decide +kernel
theorem c1499tlr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tlr.values = true := by
  decide +kernel
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1499tll c1499tlr (by decide +kernel) c1499tll_closed c1499tlr_closed
theorem c1499trl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trl.values = true := by
  decide +kernel
theorem c1499trr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trr.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1499trl c1499trr (by decide +kernel) c1499trl_closed c1499trr_closed
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 3877575557
noncomputable def c1500tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc0c3c33f33f000c0c300fc0ff0
noncomputable def c1500tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c1500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1500tll c1500tlr
noncomputable def c1500trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8ffdc3f43fdcff7ffd
noncomputable def c1500trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c1500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1500trl c1500trr
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1500t⟩
theorem c1500tll_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tll.values = true := by
  decide +kernel
theorem c1500tlr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tlr.values = true := by
  decide +kernel
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1500tll c1500tlr (by decide +kernel) c1500tll_closed c1500tlr_closed
theorem c1500trl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trl.values = true := by
  decide +kernel
theorem c1500trr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500trr.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1500trl c1500trr (by decide +kernel) c1500trl_closed c1500trr_closed
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 3877575577
noncomputable def c1501tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c33f3cfccfc0ff000c0c300fc3ff0
noncomputable def c1501tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f13ff3ffc03c43f1
noncomputable def c1501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1501tll c1501tlr
noncomputable def c1501trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ecfc8ff2ffcbffd0ff73fd3ff43f2
noncomputable def c1501trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c1501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1501trl c1501trr
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1501t⟩
theorem c1501tll_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tll.values = true := by
  decide +kernel
theorem c1501tlr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tlr.values = true := by
  decide +kernel
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1501tll c1501tlr (by decide +kernel) c1501tll_closed c1501tlr_closed
theorem c1501trl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501trl.values = true := by
  decide +kernel
theorem c1501trr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501trr.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1501trl c1501trr (by decide +kernel) c1501trl_closed c1501trr_closed
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 3877575597
noncomputable def c1502tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb59a000e3500038075cb83b963ae6333ae580038d400015ccc601d66800048c00000000600ee58000180b59a0000602d66800048c
noncomputable def c1502tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb5ac000ead40000eb999d01dc000eab5d6b0003ab5759a01d53900000003281ebac01d7361d6b0075cd8b5ac01d73600006663281
noncomputable def c1502tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025155488984) c1502tlll c1502tllr
noncomputable def c1502tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13194e09d6b0eb9dd9b5ac3ae77640000065382ef5c3ae7764eeb0eb9dd93f5c3ae7765dd70eb9dd9b75c3ae7767aeb0eb9dd9
noncomputable def c1502tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb5bb5cefae8eeed73bebaebbb5cefae9d6ed73beba75ac01d5a98003d73beba01dd5ccd639d6b00006a6b5ac0001a9807ed73beba
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820686) c1502tlrl c1502tlrr
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31959260633) c1502tll c1502tlr
noncomputable def c1502trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb75d5cefb68077573beda3f5d5cefb69dd7573bedaebac000db1ad6b00036c6777b5cefaeadded73bebaef7b5cefae8eeb0eb96c6
noncomputable def c1502trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf998dc5edd700755e6ef5c01d57980038003717b5ad5cefb68fd700755e63bad5cefb6baeb573beda75ad5cefb69dd700755e6
noncomputable def c1502trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112254222042) c1502trll c1502trlr
noncomputable def c1502trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xebac3aa6cddd6b0009b37b5ac0026cdceeb0ea9b3701dd5cc6cbceeb0009b37775c01c6cbedd70071b2fef5c01c6cbfaeb0009b37
noncomputable def c1502trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a3ae5dbcfde8eb976f777a3ae5dbedde8eb976febba3ae5dbdd6e8eb976fb5ac01c6cdc07e8eb976f3bba3ae5dbed6e8eb976f
noncomputable def c1502trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2021587884855) c1502trrl c1502trrr
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088506239791) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090610511546) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x75c8075ae67998c0018000), (unpackWindows 20 3 5 0xef7b6ef5dde9fbdb5baeb77aee9ddd01fb6b59d6b75d63baddebadd73bae3f5c03b80038000), c1502t⟩
theorem c1502tlll_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlll.values = true := by
  decide +kernel
theorem c1502tllr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tllr.values = true := by
  decide +kernel
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025155488984) c1502tlll c1502tllr (by decide +kernel) c1502tlll_closed c1502tllr_closed
theorem c1502tlrl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlrl.values = true := by
  decide +kernel
theorem c1502tlrr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlrr.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820686) c1502tlrl c1502tlrr (by decide +kernel) c1502tlrl_closed c1502tlrr_closed
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31959260633) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trll_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trll.values = true := by
  decide +kernel
theorem c1502trlr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trlr.values = true := by
  decide +kernel
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112254222042) c1502trll c1502trlr (by decide +kernel) c1502trll_closed c1502trlr_closed
theorem c1502trrl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trrl.values = true := by
  decide +kernel
theorem c1502trrr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trrr.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2021587884855) c1502trrl c1502trrr (by decide +kernel) c1502trrl_closed c1502trrr_closed
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088506239791) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090610511546) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 3877583237
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc33000c00c303030c300c
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7fcc0f333cc3f300f1
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ecfc8ff2ffcb0fd3fc7ff103f43f2
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe0ffb3fe3ff8ccf
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 3877583257
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c03f2300f80ffe003c433f1000c330300cf30c0fd
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
