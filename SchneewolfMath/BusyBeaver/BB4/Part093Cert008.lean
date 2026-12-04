import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c857M : Machine 4 := unpackMachine4 8990712677
noncomputable def c857tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6394eaa86266e53aaa0006006eaa8626601baaa2699806eaa800080001231899800048c0000000060089380001809a4e0000602699800048c
noncomputable def c857tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x60071aa8626601c6aa000646aeaa862671abaaa2699c6aeaa80018eabaaa1899baaeaa80019153aaa1899c54eaa89a67153aaa2699baaeaa8
noncomputable def c857tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652605049512) c857tllll c857tlllr
noncomputable def c857tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x646b1aa862671ac6aa00063ab1aa86266eac6aa2699bab1aa800191546aa1899c551aa80018e546aa1899b951aa89a66e546aa2699c551aa8
noncomputable def c857tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x63aae4d46266eab9350006454e4d462671539352699c54e4d40018e539351899b94e4d4001801b9351899806e4d49a6601b9352699b94e4d4
noncomputable def c857tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652619086504) c857tllrl c857tllrr
noncomputable def c857tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652545424040) c857tlll c857tllr
noncomputable def c857tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x645514d46267154535000639514d46266e545352699b9514d4001801c535189980714d400191ab9351899c6ae4d49a671ab935269980714d4
noncomputable def c857tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1334800389d000037298c40000003201000038a9844044800389d00191ac5351899c6b14d40018eac5351899bab14d49a66eac5352699c6b14d4
noncomputable def c857tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652617643220) c857tlrll c857tlrlr
noncomputable def c857tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc48dca8cd4cd2372a3340000e356310000a8d58c40005635631000037558c400029d5631000157298c40002a2a631000158a98c400055d5631
noncomputable def c857tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3123756335334aa2a8cd031358aa335334d62a8cd031238aa3353348e2a8cd4cd2a72a3340c4d5ca8cd4cd3572a3340c4aa2a8cd
noncomputable def c857tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52791388365) c857tlrrl c857tlrrr
noncomputable def c857tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43820593) c857tlrl c857tlrr
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652606489812) c857tll c857tlr
noncomputable def c857trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1334d6358cd01120000e080c4aa358cd4cd2a8d63340c4d6358cd4cd357563340c48e358cd0312a756335334a9d58cd031357563353348e358cd
noncomputable def c857trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13348e2a9ba0312a8aa6e80c4d5ca9ba4cd3572a6e80c48e2a9ba4cd2372a6e80c4a9ca9ba0312000e6e933480039ba0312372a6e9334a9ca9ba
noncomputable def c857trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319762920322) c857trlll c857trllr
noncomputable def c857trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13348e359ba0312a8d66e80c4d5d59ba4cd357566e80c48e359ba4cd237566e80c4a9d59ba031358aa6e9334d62a9ba031237566e9334a9d59ba
noncomputable def c857trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1334d5ca746031238a9d180c4a9ca7464cd2a729d180c4d5ca7464cd2000dd180c48dca746031358d66e9334d6359ba0312000dd193348dca746
noncomputable def c857trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319807179194) c857trlrl c857trlrr
noncomputable def c857trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319807134138) c857trll c857trlr
noncomputable def c857trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1334d5d5746031238d5d180c4a9d57464cd2a755d180c4d5d57464cd358a9d180c48dd57460312a8a9d19334aa2a746031358a9d193348dd5746
noncomputable def c857trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2699b94e5270019153949e699806e5270018e53949d899b94e5274cd358d5d18006006e5270312a8d5d19334aa35746031358d5d19899806e527
noncomputable def c857trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319777818438) c857trrll c857trrlr
noncomputable def c857trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x269980715270018e54549e699c6ae527000801c549d89980715279a66eab949c00646ae5279a67153949c0063aae5276266eab949d899c6ae527
noncomputable def c857trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a671ac549e699bab152700191ac549d899c6b15279a67154549c0063ab15279a66e54549c00645515276267154549d899bab1527
noncomputable def c857trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1690532386087) c857trrrl c857trrrr
noncomputable def c857trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1690544956711) c857trrl c857trrr
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319777773382) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319777425613) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xac6aa8d471ad5d553aa3756358bab18aa2e544038c6ae755d1539ca7006eac54a8a871555ca539437280018000), (unpackWindows 8 3 5 0x9a66c4cc0062669031202240020000), c857t⟩
theorem c857tllll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tllll.values = true := by
  decide +kernel
theorem c857tlllr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlllr.values = true := by
  decide +kernel
theorem c857tlll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652605049512) c857tllll c857tlllr (by decide +kernel) c857tllll_closed c857tlllr_closed
theorem c857tllrl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tllrl.values = true := by
  decide +kernel
theorem c857tllrr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tllrr.values = true := by
  decide +kernel
theorem c857tllr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652619086504) c857tllrl c857tllrr (by decide +kernel) c857tllrl_closed c857tllrr_closed
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652545424040) c857tlll c857tllr (by decide +kernel) c857tlll_closed c857tllr_closed
theorem c857tlrll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlrll.values = true := by
  decide +kernel
theorem c857tlrlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlrlr.values = true := by
  decide +kernel
theorem c857tlrl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652617643220) c857tlrll c857tlrlr (by decide +kernel) c857tlrll_closed c857tlrlr_closed
theorem c857tlrrl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlrrl.values = true := by
  decide +kernel
theorem c857tlrrr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlrrr.values = true := by
  decide +kernel
theorem c857tlrr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52791388365) c857tlrrl c857tlrrr (by decide +kernel) c857tlrrl_closed c857tlrrr_closed
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43820593) c857tlrl c857tlrr (by decide +kernel) c857tlrl_closed c857tlrr_closed
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652606489812) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trlll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trlll.values = true := by
  decide +kernel
theorem c857trllr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trllr.values = true := by
  decide +kernel
theorem c857trll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319762920322) c857trlll c857trllr (by decide +kernel) c857trlll_closed c857trllr_closed
theorem c857trlrl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trlrl.values = true := by
  decide +kernel
theorem c857trlrr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trlrr.values = true := by
  decide +kernel
theorem c857trlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319807179194) c857trlrl c857trlrr (by decide +kernel) c857trlrl_closed c857trlrr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319807134138) c857trll c857trlr (by decide +kernel) c857trll_closed c857trlr_closed
theorem c857trrll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trrll.values = true := by
  decide +kernel
theorem c857trrlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trrlr.values = true := by
  decide +kernel
theorem c857trrl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319777818438) c857trrll c857trrlr (by decide +kernel) c857trrll_closed c857trrlr_closed
theorem c857trrrl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trrrl.values = true := by
  decide +kernel
theorem c857trrrr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trrrr.values = true := by
  decide +kernel
theorem c857trrr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1690532386087) c857trrrl c857trrrr (by decide +kernel) c857trrrl_closed c857trrrr_closed
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1690544956711) c857trrl c857trrr (by decide +kernel) c857trrl_closed c857trrr_closed
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319777773382) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319777425613) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 8997112677
noncomputable def c858tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x64553aa8625f154eaa00060071aa8625e01c6aa1e978071aa800080001231897800048c0000000060089380001807a4e0000601e97800048c
noncomputable def c858tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1801c53500064eb3aa8625f3aceaa1e97ceb3aa800191aceaa1897c6b3aa80019354eaa1897cd53aa87a5f354eaa1e97c6b3aa8
noncomputable def c858tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102324968104) c858tlll c858tllr
noncomputable def c858tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a5f1acd351e97cd534d400191acd351897c6b34d47a5f154d3500064d534d47a5e01c535000645534d4625f154d351897cd534d4
noncomputable def c858tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa9d58c40002a6a631000159a98c40000e35631000038a9844044800389d625f3acd351e97ceb34d40000000c8052f4800389d
noncomputable def c858tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693136084) c858tlrl c858tlrr
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689935877332) c858tll c858tlr
noncomputable def c858trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4bd2a9d66f40c48e359bd4bd238d66f40c4aa759bd4bd2a9aa6f40c4d66a9bd031238aa6f52f48e2a9bd0312a9aa6f52f4d66a9bd
noncomputable def c858trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x31359a9f392f48e2a7ce0312a9a9f392f4aa6a7ce0312000df192f480037c64bd359d66f404480003824bd20000e080c48e2a7ce
noncomputable def c858trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52838226365) c858trll c858trlr
noncomputable def c858trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19154d49c0020071527625e01c549de9780715274bd2a9d5f380c4d6757ce031238d5f392f48e357ce0312a9d5f392f4d6757ce
noncomputable def c858trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a5f3acd49de97c6b352700193acd49d897ceb35277a5f354d49c00646b35277a5f154d49c0064d53527625f354d49d897c6b3527
noncomputable def c858trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1690008106279) c858trrl c858trrr
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302673663950) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90658353) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x567554ea38d6759c6b39aa7154c038d66a54d438a80018000), (unpackWindows 8 3 5 0x7a5ec4bc00625e9031202240020000), c858t⟩
theorem c858tlll_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlll.values = true := by
  decide +kernel
theorem c858tllr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tllr.values = true := by
  decide +kernel
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102324968104) c858tlll c858tllr (by decide +kernel) c858tlll_closed c858tllr_closed
theorem c858tlrl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlrl.values = true := by
  decide +kernel
theorem c858tlrr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlrr.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693136084) c858tlrl c858tlrr (by decide +kernel) c858tlrl_closed c858tlrr_closed
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689935877332) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trll_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trll.values = true := by
  decide +kernel
theorem c858trlr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trlr.values = true := by
  decide +kernel
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52838226365) c858trll c858trlr (by decide +kernel) c858trll_closed c858trlr_closed
theorem c858trrl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trrl.values = true := by
  decide +kernel
theorem c858trrr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trrr.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1690008106279) c858trrl c858trrr (by decide +kernel) c858trrl_closed c858trrr_closed
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302673663950) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90658353) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 9003512677
noncomputable def c859tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x85385c3584cd214e160d613342558583584cd152c7000003000000000000c004247000003004cb1c00000c0000040000090c
noncomputable def c859tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4000d725f214e10000d35c2558400034d7000103586df388538435dc4cd095610d7713340004000d77ce000105dc6df38
noncomputable def c859tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164245737444148) c859tlll c859tllr
noncomputable def c859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x8538435dc353614e170d60d4d25585c358353614e160d60d4d0000186df4104000071b7d0412558583583534000071b390412552c00035c74000061b390410042400035c7400105dc6c97c000000003100400000d7390118532c00035c7400000d77d041
noncomputable def c859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 69617502588) c859tll c859tlr
noncomputable def c859trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5614c00002c38954b000007024e14c00002c380109000007020102583586d54040970d61b550102435dc6d5614cb00000702
noncomputable def c859trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1025835855b958535dc3616240955770d858902553583616201024000355793853358361625614cd60d858938535dc36162
noncomputable def c859trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 284039072189198) c859trll c859trlr
noncomputable def c859trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x40955770d621d38535dc358875614d770d621d5853358358874095400d770bd38533583588740954d60d621d38530035dc2f00040d61b389c00105dc6ce274095400d785c804090d77156e4e14c00d785c958530035e1720001000d7389d58530035dc2f
noncomputable def c859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4438594295150) c859trl c859trr
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164244070272333) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0xd771771b3586dc35860d6000d75dc34d60d0000c0000), (unpackWindows 12 3 6 0x2558614e14095558534e14c00102552e14cb010240109000100000), c859t⟩
theorem c859tlll_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tlll.values = true := by
  decide +kernel
theorem c859tllr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tllr.values = true := by
  decide +kernel
theorem c859tll_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164245737444148) c859tlll c859tllr (by decide +kernel) c859tlll_closed c859tllr_closed
theorem c859tlr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tlr.values = true := by
  decide +kernel
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 69617502588) c859tll c859tlr (by decide +kernel) c859tll_closed c859tlr_closed
theorem c859trll_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trll.values = true := by
  decide +kernel
theorem c859trlr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trlr.values = true := by
  decide +kernel
theorem c859trl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 284039072189198) c859trll c859trlr (by decide +kernel) c859trll_closed c859trlr_closed
theorem c859trr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trr.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4438594295150) c859trl c859trr (by decide +kernel) c859trl_closed c859trr_closed
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164244070272333) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 9013112677
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff8c320f04cfd30f830103f03fc0fc0030f0c00f000f00c1
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 9019512677
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffc0c0403c03f00f000c3c300fc0cfc
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f3fcfe0ff8ffef0f80fe30c83f230f8cfe
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 9022712677
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc040fc0ff03f000c3c3003c003c
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe033cc3e0f04cfd30c8cfe
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 10369912677
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f3cc3233f43fd0cc803c0304cf000c3c303fc00fd
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 10497912677
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3320ff4c320f0c03c0304cf000c3c303fc0cfd
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 10753912677
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cf0ff4c320cc803c0304cf000c3c303fc0cfd
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 10817912677
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30430fd3ffc0003c030f033f03cfc0fc30000c0f0303fcc03ff0
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0300c0f0303f0c0f320fcc8303203ff43ffd0f0c80003
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 11009912677
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3cc320ff4ffd0cc803c0304cf000c3c303fc0cfd
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 11457912677
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf0ff4c320cc803c0304cf000c3c303fc0cfd
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 11905912677
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c3cfc0fff0000f0fc30000c0f030030c0ff30
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0fcc80f0300f3c30320c3f43cfd0fff43c32
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 2) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 12033912677
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f4003c0030433f0000c0f0300fcc03ff0
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c03c303f0c0f3203ff43032030c80f03
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 14085112677
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c133f3cfc030403c00c3030f0c303c
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc32f304cfdf3f7c0e
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 14088312677
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffc0ef3f4c320fff0c1c0040c133f0030f0c003cf3f0cfd
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 14101112677
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc32f3f4c32f0380c133f3cfc30f0030f0c003cf0f0cfd
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 14104312677
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cfc0304c3d30f3c3c00c3c3000f0cfc
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0380fff3f4c32f0c8cff
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 14110712677
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc32f038c3f33f00c100c3c3000f0cfd
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 14117112677
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f4c320fffcfc030403c00c3c3033f0cfd
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 14120312677
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307cfcf0040c100f303c00c3030f0c0cfc
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc32f304cfdf3f7c3e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 14123512677
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0f8c32f0c83ff33f7cfc030403c00c3c3033f3cfd
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 14133112677
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c32f0f8cfc00c3c3000f00c1
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 14136312677
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c32f0f8cfc00c3c3000f00c1
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 14139512677
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffefffbcfef0f8cfe0ff8c320304cfd33f0030f0c003c3ff03f2
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 14142712677
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7cfc0307c3c00c3c3000f0cfc
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30cbc32f0fbcff
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 15361912677
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff33f4c3200f0030f0c00c1
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 16645112677
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccfd30c8ccec0f00c100c3c3000f30c1
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 16654712677
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcc32333b03f03070c100c3c3000f0cfd
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 16661112677
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf3f3c0307c3c00c3c3000f033c
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3383ff3fffcf230cbc3233c8cce
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 16670712677
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30cbc3c00c3c3000f00c1
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33ff3c8ccef338f3f
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 16677112677
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3233f83fff3f40c133f403c00c3c30f0f0c32
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 16680312677
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0f40c1c304cc100f303c00c3030f0c3c01
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff33fbcfef3f4c32f0f8cff
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 16683512677
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83ff30c8cfdf3f403c00c3c300307c32
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 16686712677
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccfef3f83ff30c8cfdf3f403c00c3c300307c32
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 16693112677
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c3233f83fc00c3c3000f00c1
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 16699512677
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffefffbcfef0f8cfe0ff8c320304cfd33f0030f0c003c3ff03f2
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 16702712677
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3233f80c100c3c3000f0cfd
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 17985912677
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c13307cc100f303c00c3030f0c00c1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30cbc03f0ffcff
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 18049912677
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70c133f700100c3c3000f00c1
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 18305912677
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f4c3c00c3c3000f3c3c
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cbc03f0ffcff
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 18369912677
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0f4cfdf3f40c100c3c3000f0c3d
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 18625912677
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30c8cfdf3f403c00c3c300307c33
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 18689912677
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c3030f0c3c01
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccfff3f4c32f0cfcff
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 18753912677
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff30c8cfdf3f403c00c3c300307c32
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 19009912677
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30c8cfdf3f403c00c3c300307c33
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 20501112677
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf07ffc03043fc03f3cfc3ff0f3cf0f033c00f0030f0c03f030f3f3c
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcfce333bcceff38c0e3fcbff233cbcfd30cbc32f3cbc0e
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 20510712677
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf00fc00f3c3c0cf3cf00fc3f3000c3c3003c3ff0
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30c8cfdf3f4ffdfff00c1f3f03fc3ff03c1
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c904tll c904tlr
noncomputable def c904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e3338c0ef038f0ef3c8ff23ccbf3233cbff2
noncomputable def c904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcf3ffcfc3ff30ffc3f3f3bfce00fc33f
noncomputable def c904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c904trl c904trr
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904trl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trl.values = true := by
  decide +kernel
theorem c904trr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trr.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c904trl c904trr (by decide +kernel) c904trl_closed c904trr_closed
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 20517112677
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffcfff3c3c03f03f000c3c3000f3cfc
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0fffc3e33fbc32f3f4c3230fbcfe
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 20520312677
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400c103f04f03d000f003fc000c0f03003fc00ffc
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30ff00ffc33ff0c3f833fe3cff4fffd0c0c83ffe
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 2) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 20523512677
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c133f4ffcfff00c100f00fc00c3c300fc03fc
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe30cbc3230fbcfe
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 20533112677
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff30f8cfd30c8cfe03040fc0ff03f000c3c3000f03c1
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 20539512677
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c133f43fc3ff00c100f00fc00c3c300fc0cfc
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3fe3ffbffe03f8cfe0fc8c3ef0fbcfe
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 20542712677
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff80ff30f8cfd30c8cfe03040fc0ff03f000c3c3000f03c1
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 21765112677
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070fc0ff33fc00f303c00c3030f0c00fc
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffccce3f383ff33f4c320f073c13f04c0e
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 21774712677
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0400c10c30730c1300f003fc000c0f030000f0c3fc
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fff30ce300fc03ff0c0cb3032cff0430fdcc3f430ce
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 21781112677
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x74db3bb472eb36ceed00070073bb472ea01ceed2aba8073bb400080001231cba800048c000000006008938000180aa4e0000602aba800048c
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1754800399d0000d9b5ce40000003201000039b5c44044800399d001d36c1771cbacdb05dc001c01c1771cba80705dcaaea01c1772abacdb05dc
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936362711988) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe5b66dac25d56d9b6b097558003ac2039639b6b097558e6dac201120000e0975480003825d5639b67540e5b66d9d55d56d9b67540e58003ac2
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cbacdb36afaaeb36cdabdcba80736a7aaea01cda9c0074db36af03aed9b613975bb66d84e5d6e000e1380eb8e6d84e5d6e39b613800200736a7
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63216564302) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61621066197) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d980736cda39b40018000), (unpackWindows 9 3 5 0x557572ea003975581cb5d5202240020000), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936362711988) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63216564302) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61621066197) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 21790712677
noncomputable def c914tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2759806eaac9d660001230006006eaac656601baab0002000048c0000000060089380001809a4e0000601959800048c
noncomputable def c914tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x63971aac001801c6ab19598071aac9d6601c6ab1959c56eaac6566e5baab2759b96eaac001915baab2759c56eaac
noncomputable def c914tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1670834860) c914tlll c914tllr
noncomputable def c914tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdcb631000038ad844044800389dacd2000e276759c571aac9d66e5c6ab00064571aac656715c6ab00000003201
noncomputable def c914tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b3aae2b8cd032a38ae336b3a8e2b8cd032ab8ae3340caadcb8cd0000b8ad8c40ca8dcb8cdacea372e336b3aadcb8cd
noncomputable def c914tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48018993) c914tlrl c914tlrr
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1742072126124) c914tll c914tlr
noncomputable def c914trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b3a8e2b9ba032ab72e6eab3aadcb9ba032a38ae6e80ca8dcb9baacd20000e080ca80039baacea000e6eab3a8dcb9ba
noncomputable def c914trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b3a8e2b746032ab72dd1ab3aadcb746032a38add180ca8dcb746aceab8ae6e80ca8003746acea000dd1ab3a8dcb746
noncomputable def c914trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54406592954) c914trll c914trlr
noncomputable def c914trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1959b96e5d7656601b975e759806e5d70018e5b975e75980715a7aceab8add1800200715a7656601c569c006006e5d7
noncomputable def c914trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2759c5715d79d66e5c575c00645715d7656715c575c00639715d7001915b975d959c56e5d79d6715b975d959b9715d7
noncomputable def c914trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704144786903) c914trrl c914trrr
noncomputable def c914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54406592326) c914trl c914trr
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829634) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8ae2e5c4038c56e72dc01b97158e2b5b96372c0018000), (unpackWindows 9 3 5 0x5675032b3acd959800cacd202240020000), c914t⟩
theorem c914tlll_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tlll.values = true := by
  decide +kernel
theorem c914tllr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tllr.values = true := by
  decide +kernel
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1670834860) c914tlll c914tllr (by decide +kernel) c914tlll_closed c914tllr_closed
theorem c914tlrl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tlrl.values = true := by
  decide +kernel
theorem c914tlrr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tlrr.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48018993) c914tlrl c914tlrr (by decide +kernel) c914tlrl_closed c914tlrr_closed
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1742072126124) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914trll_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trll.values = true := by
  decide +kernel
theorem c914trlr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trlr.values = true := by
  decide +kernel
theorem c914trl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54406592954) c914trll c914trlr (by decide +kernel) c914trll_closed c914trlr_closed
theorem c914trrl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trrl.values = true := by
  decide +kernel
theorem c914trrr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trrr.values = true := by
  decide +kernel
theorem c914trr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704144786903) c914trrl c914trrr (by decide +kernel) c914trrl_closed c914trrr_closed
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54406592326) c914trl c914trr (by decide +kernel) c914trl_closed c914trr_closed
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 2) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829634) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 21797112677
noncomputable def c915tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1915ceab00060071aac655e01c6ab1f578071aac00080001231957800048c0000000060089380001807a4e0000601f57800048c
noncomputable def c915tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e6b631000038ad844044800389dabd2000e275f57cd73aac7d5f15ceab00064d73aac655f35ceab00000003201
noncomputable def c915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741547846316) c915tll c915tlr
noncomputable def c915trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x32ab9adf3aafa80037c6032a38adf3aafa8e2b7ce01120000e0aaf48000382abea38ae6f40caae6b9bdabeab9ae6f40ca80037c6
noncomputable def c915trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f57cd735d77d5f15cd75c0064d735d7655f35cd75c00645735d7000801c569d95780715a77d5e01c569d957c5735d7
noncomputable def c915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953509779406) c915trl c915trr
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54373038525) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135ce2b980715cd638ac0018000), (unpackWindows 9 3 5 0x55f5032afabd957800cabd202240020000), c915t⟩
theorem c915tll_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tll.values = true := by
  decide +kernel
theorem c915tlr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tlr.values = true := by
  decide +kernel
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741547846316) c915tll c915tlr (by decide +kernel) c915tll_closed c915tlr_closed
theorem c915trl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915trl.values = true := by
  decide +kernel
theorem c915trr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915trr.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953509779406) c915trl c915trr (by decide +kernel) c915trl_closed c915trr_closed
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54373038525) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 21803512677
noncomputable def c916tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc56000e677715800399d0000000c8040000e6d7110112000e6740070073cb4001d3bd72d22b380001800000000060089380001800008000123000756f5cb4
noncomputable def c916tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d98800058e8ee200016380448000382cc560000e0b715800038203b37adeb1731ddeb7ac503b239deb1731d8e77ac5dc7639deb1771ddeb7ac5
noncomputable def c916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99276601) c916tll c916tlr
noncomputable def c916trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23b88073dde76633bd777b31ddeb78d6dc777ade359d988073ddecc7639de35b71d8e778d6cc76000e33b71d80038ce03b239de3580ecdeb78d6
noncomputable def c916trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d98d6f5bef8ee35bd6fbc00756f56e776633bd6fbe3b8cef5bef766201ceebe3b88073baf76635bd777a3b8d6f5dde000801cda9c0074ef56e7
noncomputable def c916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454790823390) c916trl c916trr
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63484999886) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adc73bd6f59dea01cc0018000), (unpackWindows 11 3 5 0x1b8ef31d81d98ee2ecc40076e2bcc5602240020000), c916t⟩
theorem c916tll_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tll.values = true := by
  decide +kernel
theorem c916tlr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tlr.values = true := by
  decide +kernel
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99276601) c916tll c916tlr (by decide +kernel) c916tll_closed c916tlr_closed
theorem c916trl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916trl.values = true := by
  decide +kernel
theorem c916trr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916trr.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454790823390) c916trl c916trr (by decide +kernel) c916trl_closed c916trr_closed
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63484999886) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 21806712677
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f00ffc30fd0c0c830fe00ff000c1000c0f030000f00fc1
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 21813112677
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ffcc3e33f4c3233f83fc030403c00c3c3003f03c1
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 21819512677
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffc03043c103f0cfc00c3c3000f03fc
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3fe3ffbffe03f8cfe0fc8c3ef0fbcfe
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 21822712677
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33f8c3230f8ffe0f043fc030403c00c3c3003f0cfd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 23045112677
noncomputable def c921tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc03f30fc33f003c00c3030f0c303c
noncomputable def c921tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cc1f3040c1cff0ffcfff30c1
noncomputable def c921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c921tll c921tlr
noncomputable def c921trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c0ef038ff230c83f2cfcbff2
noncomputable def c921trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffffce0f3b3ce3f383ff
noncomputable def c921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c921trl c921trr
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921tll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tll.values = true := by
  decide +kernel
theorem c921tlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlr.values = true := by
  decide +kernel
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c921tll c921tlr (by decide +kernel) c921tll_closed c921tlr_closed
theorem c921trl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trl.values = true := by
  decide +kernel
theorem c921trr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trr.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c921trl c921trr (by decide +kernel) c921trl_closed c921trr_closed
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
