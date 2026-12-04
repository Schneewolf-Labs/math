import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c987M : Machine 4 := unpackMachine4 22796717207
noncomputable def c987tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16f281000a03e69c000000022810000c488a0405e3e39a48000000004000003d891000001462440005e5239a48
noncomputable def c987tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f24b7b3498002bd8958a000b4625628bc90000382000195bd8540001f34615000b1cd2fc4002800058a
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39252609) c987tll c987tlr
noncomputable def c987trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16ef8e5748002800be3e000ac4af8fb92d656f8b2017800024b805e3d8992e017946264bb92d1f348b2
noncomputable def c987trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f259a473ac002c72b7df2f24b7c73ac000312b7970000b7b120c000668c4830000002de5c05e0007ccb
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24648062418) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 809977302310) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa472f8e407c9f34cd22b7c72b7e68c5bd91cad895800ba312f6240038000), (unpackWindows 4 3 5 0x1785e480028000), c987t⟩
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tll.values = true := by
  decide +kernel
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlr.values = true := by
  decide +kernel
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39252609) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trl.values = true := by
  decide +kernel
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trr.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24648062418) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 809977302310) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 22796733207
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3003fc30323003830ce00fc40f3d0000033c0000c70032
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 22796741207
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d0fcf433f13cfc7f3f1fcf0000310000033c03cf0003f1
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f3003fcf0cefc338c0f33003bc00effcf700320c0c830ce
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 22796749207
noncomputable def c990tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc73313f03fc000003c0cf00031
noncomputable def c990tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7f3d0ff73fd0cf733dcfc4ff1ffc4f3d
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c990tll c990tlr
noncomputable def c990trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33b00e033b0ce3fcbff230c8cf2f3c800e
noncomputable def c990trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff03cf0f3cf38fceff380ff
noncomputable def c990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c990trl c990trr
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tll.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tlr.values = true := by
  decide +kernel
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990trl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990trl.values = true := by
  decide +kernel
theorem c990trr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990trr.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c990trl c990trr (by decide +kernel) c990trl_closed c990trr_closed
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 22796773207
noncomputable def c991tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x2281000004b56228185750000f7960ad750000f796000005000f7968d4310000f796083b50000f7960000003de4b100000000000010000000ba5ab100000ba3dd3794075750000f7960
noncomputable def c991tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x756ba01ef2ac1856ba01ef2ac1d41da01ef2ac183aba01ef2ac1d42ba01ef2ac10000001ef259576a1801ef2ac10000092d2d281000000012d281000006ad2d281000004dd2d595aea1801ef2ac1
noncomputable def c991tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3163955841) c991tlll c991tllr
noncomputable def c991tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x756b53dd2dae9856b53dd2dae9aea153dd2dae983ab53dd2dae9d42b53dd2dae92ea0e3dd2dae9d41d53dd2dae9857503dd2dae183b503dd2dae1757503dd2dae1ad7503dd2dae176a153dd2dae9
noncomputable def c991tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xba00000826000baba5ab826000053de4b48a862180000081eaea180000081e0175000000382000050000048a00005ba6f2ae9c431000000382d43100000038200005ba5ab48a
noncomputable def c991tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3050823681759977) c991tlrl c991tlrr
noncomputable def c991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3050844151818945) c991tll c991tlr
noncomputable def c991trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x54b569d3600005bc969d36017504dd2d72e0175001ef272e0000500009d36856ba000f7826ad6ba000f7826d42ba000f782676a18000f782683aba000f7826756ba000f7826d41da3dd37826
noncomputable def c991trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x83b55000f74ca75755000f74ca2ea0eba6e9d362ea0e000f74cad4315000f74ca756b501ee9d36856b501ee9d3683ab501ee9d3676a1501ee9d36aea1501ee9d36d42b501ee9d36ad6b501ee9d36
noncomputable def c991trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3731557813493046) c991trll c991trlr
noncomputable def c991trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x175001ee9bbb8621800007bc30000000009697000004b56969700000bc9696978575000007c5ead75000007c5ed431000007c5ead755000f74ca000b53dd374ca7575000007c5e83b5001ee9c5e
noncomputable def c991trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xad6ba01ee96d700005ba6e96d7d42ba01ee96d7756ba01ee96d7856ba01ee96d7aea1801ee96d7d41da01ee96d7aea1800007bc3000ba00007bc376a1801ee96d783aba01ee96d7
noncomputable def c991trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2086976148765635) c991trrl c991trrr
noncomputable def c991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2347822398534858) c991trl c991trr
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 799902316582) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0x3dd37000f701ef24dd2d3de4bba5abba6e901ee9bc9694b569000090000700000), (unpackWindows 27 4 5 0xad6ba856ba756bad42ba83abad41da000baaea1876a1886218ad6b5856b5756b5d42b583ab5aea1576a15d41d5ad750857507575083b5001750d43102ea0e0000500000), c991t⟩
theorem c991tlll_closed : every (GhostNGram.checkLocal c991M c991S 3) c991tlll.values = true := by
  decide +kernel
theorem c991tllr_closed : every (GhostNGram.checkLocal c991M c991S 3) c991tllr.values = true := by
  decide +kernel
theorem c991tll_closed : every (GhostNGram.checkLocal c991M c991S 3) c991tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3163955841) c991tlll c991tllr (by decide +kernel) c991tlll_closed c991tllr_closed
theorem c991tlrl_closed : every (GhostNGram.checkLocal c991M c991S 3) c991tlrl.values = true := by
  decide +kernel
theorem c991tlrr_closed : every (GhostNGram.checkLocal c991M c991S 3) c991tlrr.values = true := by
  decide +kernel
theorem c991tlr_closed : every (GhostNGram.checkLocal c991M c991S 3) c991tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3050823681759977) c991tlrl c991tlrr (by decide +kernel) c991tlrl_closed c991tlrr_closed
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 3) c991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3050844151818945) c991tll c991tlr (by decide +kernel) c991tll_closed c991tlr_closed
theorem c991trll_closed : every (GhostNGram.checkLocal c991M c991S 3) c991trll.values = true := by
  decide +kernel
theorem c991trlr_closed : every (GhostNGram.checkLocal c991M c991S 3) c991trlr.values = true := by
  decide +kernel
theorem c991trl_closed : every (GhostNGram.checkLocal c991M c991S 3) c991trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3731557813493046) c991trll c991trlr (by decide +kernel) c991trll_closed c991trlr_closed
theorem c991trrl_closed : every (GhostNGram.checkLocal c991M c991S 3) c991trrl.values = true := by
  decide +kernel
theorem c991trrr_closed : every (GhostNGram.checkLocal c991M c991S 3) c991trrr.values = true := by
  decide +kernel
theorem c991trr_closed : every (GhostNGram.checkLocal c991M c991S 3) c991trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2086976148765635) c991trrl c991trrr (by decide +kernel) c991trrl_closed c991trrr_closed
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 3) c991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2347822398534858) c991trl c991trr (by decide +kernel) c991trl_closed c991trr_closed
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 3) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 799902316582) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 22796789207
noncomputable def c992tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x392d656fbc900007cd1a5752d656fbc9000005bca04000000228100007488a04000256f281bf2403e69a25a900f9a682f2403e69a352d6579a480000000040000034e9100e4b595e692000280f9a70
noncomputable def c992tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xbc9656fbe9e5f87cd2f265a9656fbe9bdf87cd2f24b7e1f34bc995f87cd2f2757e1f34bc9e4b47cd2f2797e656fbc9d4b47cd2f26f7e656fbc92df995bef2657e656fbc9d5f995bef2405e1f34bc9
noncomputable def c992tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25339296713) c992tlll c992tllr
noncomputable def c992tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2fcbe56fbf196af95befc4bcbe56fbf1d5ef95befc657be56fbf1bdef95befc797be56fbf1e4af95befc405be56fbf1d4af95befc6fc92f34be996a4bcd2fa4bc92f34be9000b95befc4b7be56fbf1
noncomputable def c992tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7e00f992e2df803e64ba57e00f992ed4b403e64b805e000092e0178d3a64bb92d00f992ee4b59a3647b52d000091ee4b40002478002800058a2f240000e08000668d382000ad3a5628bc951a7d26
noncomputable def c992tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2587986232194) c992tlrl c992tlrr
noncomputable def c992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3283877297129) c992tll c992tlr
noncomputable def c992trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb7b9f2be3ed4ae7caf8fb92b9f2be3e000a74af8fa5a91f34836000a002f8f805b9f2be3ed5f995e64ba57e657992ebdf995e64bb92d657992ee5f803e64bb52d657992e2df995e64bb97e657992e
noncomputable def c992trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25abaf2be3ed5eebcaf8fb97baf2be3e95eebcaf8fb92baf2be3e2deebcaf8faf7baf2be3e016ebcaf8f8bcb9f2be3ebf2e7caf8fb97b9f2be3ebdee7caf8fb57b9f2be3e96ae7caf8fb52baf2be3e
noncomputable def c992trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575805103678) c992trll c992trlr
noncomputable def c992trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb797bf24bcaf59800051a7483bf247caf59afc90007d6696a47caf59a5a92f2bd66e4af95e574afcb80f95d2d4af95e574a5ab80f95d2bf2ebcaf8fb52800f95d22f2e03e574a5a90007d66
noncomputable def c992trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2fc92f2b7df96a4bcadf7cbc92f2b7dfd5f87cadf7e57e1f2b7dfbdf87cadf7f97e1f2b7df01787cadf7f52d1f2b7dfe4b47cadf7f92d0007ccb96a47caf30f52d0007ccb0178001f32cb7e1f2b7df
noncomputable def c992trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30586775) c992trrl c992trrr
noncomputable def c992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 810590322238) c992trl c992trr
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3675956156718) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcaf203e4f9a668d5e567cace95800b69d3469c0038000), (unpackWindows 24 3 5 0xe5f9abf2f7e4afc2df802f392d6a5abf2e5e5e5abf2f7d5ef7bde57b96f7e4afa95c05bdf922f252d480028000), c992t⟩
theorem c992tlll_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlll.values = true := by
  decide +kernel
theorem c992tllr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tllr.values = true := by
  decide +kernel
theorem c992tll_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25339296713) c992tlll c992tllr (by decide +kernel) c992tlll_closed c992tllr_closed
theorem c992tlrl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlrl.values = true := by
  decide +kernel
theorem c992tlrr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlrr.values = true := by
  decide +kernel
theorem c992tlr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2587986232194) c992tlrl c992tlrr (by decide +kernel) c992tlrl_closed c992tlrr_closed
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3283877297129) c992tll c992tlr (by decide +kernel) c992tll_closed c992tlr_closed
theorem c992trll_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trll.values = true := by
  decide +kernel
theorem c992trlr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trlr.values = true := by
  decide +kernel
theorem c992trl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575805103678) c992trll c992trlr (by decide +kernel) c992trll_closed c992trlr_closed
theorem c992trrl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trrl.values = true := by
  decide +kernel
theorem c992trrr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trrr.values = true := by
  decide +kernel
theorem c992trr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30586775) c992trrl c992trrr (by decide +kernel) c992trrl_closed c992trrr_closed
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 810590322238) c992trl c992trr (by decide +kernel) c992trl_closed c992trr_closed
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3675956156718) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 22796797207
noncomputable def c993tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd488a04000016f281bf2595e69a000280f9a7000000008a06fc900f9a6896a595e69a25a900f9a680000000040000051a91002f2403e69a0bc96579a68
noncomputable def c993tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2df8bcd2f2657e2f34bc9d4b4bcd2f2792d2f34bc90178bcd2f24b7e1f34bc995f87cd2f2792d1f34bc900007cd1a5752d1f34bc901787cd2f26f7e1f34bc9
noncomputable def c993tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39252609) c993tlll c993tllr
noncomputable def c993tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x96a40000e08bc900003822def95befc657be56fbf1bdef95befc405be56fbf1d4af95befc6fc9656fbe996a595befa4bc9656fbe9000b95befc792be56fbf1
noncomputable def c993tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdf803e64bb52d657992ee4b403e64b8b7e00f992e95f803e64b805e000092e017946a64bb92d000091e000b46a562b52d000091e2f259a3749b52d00f992e
noncomputable def c993tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c993tlrl c993tlrr
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263687773129) c993tll c993tlr
noncomputable def c993trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x95ee7caf8faf7b9f2be3ed4ae7caf8fb92b9f2be3e2dee7caf8f8002800be3e000ad4af8faf7e657992e2df995e64ba57e657992ee4b47cd20d805b9f2be3e
noncomputable def c993trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2f2f95e574afcbe5795d22f2e03e574afcb80f95d296af95e574af7baf2be3e96a003e5748b7baf2be3ed4aebcaf8fb92baf2be3e95eebcaf8fa5ab80f95d2
noncomputable def c993trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24611307070) c993trll c993trlr
noncomputable def c993trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd4b4001f32f92d0007ccb0000d4ade5f52d1f2bcc3e4b47caf30efc92f2bd6600019a3520efc91f2bd66bf24001f59a5a91f2bd6696a4bcaf598000000b797
noncomputable def c993trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x95f8bcadf7ef7e2f2b7dfe4b4bcadf7c05e2f2b7df2df8bcadf7e57e1f2b7dfbdf87cadf7c05e1f2b7dfd4b47cadf7f92d1f2b7df2df87cadf7f52d2f2b7df
noncomputable def c993trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25232964811) c993trrl c993trrr
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2587986263398) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3929196173614) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x195e407c9f34cd1abcacf95b52b001746a40038000), (unpackWindows 17 3 5 0x5efc95f85bf005e725ad4b57bde57b96f7e4afa95c05bdf922f252d480028000), c993t⟩
theorem c993tlll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlll.values = true := by
  decide +kernel
theorem c993tllr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tllr.values = true := by
  decide +kernel
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39252609) c993tlll c993tllr (by decide +kernel) c993tlll_closed c993tllr_closed
theorem c993tlrl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlrl.values = true := by
  decide +kernel
theorem c993tlrr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlrr.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c993tlrl c993tlrr (by decide +kernel) c993tlrl_closed c993tlrr_closed
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263687773129) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trll.values = true := by
  decide +kernel
theorem c993trlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trlr.values = true := by
  decide +kernel
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24611307070) c993trll c993trlr (by decide +kernel) c993trll_closed c993trlr_closed
theorem c993trrl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trrl.values = true := by
  decide +kernel
theorem c993trrr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trrr.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25232964811) c993trrl c993trrr (by decide +kernel) c993trrl_closed c993trrr_closed
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2587986263398) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3929196173614) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 22860645207
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff0f303ffccec038cce03cc0323fc7ff10fc400000c7031cfc4c32
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 22924645207
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1680001898002800048a9324000187a8c9000061e000117aca059260000382000000004000000002281000004aca04b460000382
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d18001e51a8c945f163e016917c58f99260007946a32403c58f805a00f163e000a78be8b8002be2fa2e932403c58fa4c945f163e
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671128110) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2565cb4645f17ca000a03c5f48002c5f17d2649803c5f28b4600f17ca2d1878be5199263e2f9462d18f8be51992645f17ca
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x168f8be2cc05a1e2f8b39324f8be2ce8c93e2f8b30168001e2ce4c91e2f8b30000f8bd65e4c900078b3a324001e2ce8c91e2f8b3
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31651223) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728219117894) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c4078be2f3c5e00240038000), (unpackWindows 7 3 5 0x2d28c949922d18c9300028000), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671128110) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31651223) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728219117894) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 22988645207
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x590000626000a00264b8002800048a8420000187a508000061e0000f7aca061060000382000000004000000002281000004aca04b260000382
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25081def83e2ca077be0f8b2800ef83e016403be0fa1081def83e2ca0001e0fa10800ef83e000af7be4ba108000783e9420001e0fa50800ef83e
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702478638) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5900077b3842003bdf0c0003def5978420001dece50800077b30164f7be0f800000095978420f7be0fa5083def83e2ca0f7be0f80001def597
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280ef7cb000af7bdf2e5083def7c32ca0f7bdf0c0593def7c32ca077bdf0c0591def7c32ca003bdf0e1081def7c3942077bdf0e1083def7c3
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544769103811) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23922145342) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ef79def01de00240038000), (unpackWindows 6 3 5 0x591650942108400028000), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702478638) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544769103811) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23922145342) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 21839845207
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf10000031c0c7cf1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ffcce30cbc0e333b003
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 21903845207
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf10000031c0c7cf1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ffcce30cbc0e333b003
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 22159909207
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32f0340320037cf10fc4c0d00c4f00fc03c000000c000c00cf1
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccfc0ffc30f303030f03fc00ccce000fc0e0038c0efc38303
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 22159917207
noncomputable def c1000tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c4f000000c00f003f00
noncomputable def c1000tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccbccd30c80cd0034c0df034ccd
noncomputable def c1000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1000tll c1000tlr
noncomputable def c1000trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c00c303cc0cccef038f0efc38003
noncomputable def c1000trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3ffcfc33fc0fcc3ff0ff33f
noncomputable def c1000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1000trl c1000trr
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1000t⟩
theorem c1000tll_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tll.values = true := by
  decide +kernel
theorem c1000tlr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tlr.values = true := by
  decide +kernel
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1000tll c1000tlr (by decide +kernel) c1000tll_closed c1000tlr_closed
theorem c1000trl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trl.values = true := by
  decide +kernel
theorem c1000trr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trr.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1000trl c1000trr (by decide +kernel) c1000trl_closed c1000trr_closed
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 22159933207
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff003c0ffc0ef0f4c32333803df3c43f100c40003003c0033c4c3d
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 22159989207
noncomputable def c1002tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c403103c4cf10c00f000000c00f003f00
noncomputable def c1002tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30c8f3203c8c3d3fc7ff100f7c3d
noncomputable def c1002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1002tll c1002tlr
noncomputable def c1002trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33033f3bfcec00ccce3c3bf0e033bcce
noncomputable def c1002trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccfc0ffc3ff03f0f0f3c300fc33f
noncomputable def c1002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c1002trl c1002trr
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tll_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tll.values = true := by
  decide +kernel
theorem c1002tlr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tlr.values = true := by
  decide +kernel
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1002tll c1002tlr (by decide +kernel) c1002tll_closed c1002tlr_closed
theorem c1002trl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trl.values = true := by
  decide +kernel
theorem c1002trr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trr.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c1002trl c1002trr (by decide +kernel) c1002trl_closed c1002trr_closed
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 22159997207
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403133c7cf10c00f000000c00f003f00
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bffd30c8f32f0f43fdffc403d30f4ffd
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1003tll c1003tlr
noncomputable def c1003trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c3ff3b003333bcce3f3b303
noncomputable def c1003trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffccfc0ffc3ffcff
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003trl.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003trr.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 22287893207
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc8ff3200f3430323c0c830f10f3c40031000000f00030c403f1
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fccf3f003fc30fff000fc3c33fc3830ce0f338c03f
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 22351893207
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ce3f038f30e0ccc830320f0c8f00e00fc430f10f3c40031000000300030c400cd
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff30cfc00ff330fcc03f0c0fc3c3ff030fc3033cc0fcc03f000cf0033f00fccc3
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 22479853207
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10000c0000c7cf1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcccec034c32f03bcce
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 22479861207
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10000c0000c7cf1
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcccec034c32f03bcce
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 22479877207
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10000c0000c7cf1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff033c0fc0ff333bccec034c32f038033
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 22479917207
noncomputable def c1009tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc03fc000cc033300fc0003c00000003000cc0033c00
noncomputable def c1009tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0df0034f00d0303403f1cc30000310c3c4000d
noncomputable def c1009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c1009tll c1009tlr
noncomputable def c1009trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ccfc0e0c33800330c0c83c3200c37c30d00334f00e
noncomputable def c1009trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fc303f330fc0333030cfcc333f0cfc333
noncomputable def c1009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1009trl c1009trr
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3f00), c1009t⟩
theorem c1009tll_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tll.values = true := by
  decide +kernel
theorem c1009tlr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tlr.values = true := by
  decide +kernel
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c1009tll c1009tlr (by decide +kernel) c1009tll_closed c1009tlr_closed
theorem c1009trl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trl.values = true := by
  decide +kernel
theorem c1009trr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trr.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1009trl c1009trr (by decide +kernel) c1009trl_closed c1009trr_closed
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 22479933207
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10000c0000c7cf1
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcccec0f4c32f03bcce
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 22479941207
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f703df0f7ff1cfc4ff100f7cf1f0c4cf1c0c4000300003130c43f1
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccffc0ffccec0cc0fff038c32f0c8ffd0ff73fdfff4cce
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 22479949207
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c4cf10000c0000c7cf1
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcccec0f4c32f03bcce
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 22479957207
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc403d0fc73f13fc703133c7c000000c0000c7cf1
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff30cfc33c0fcccef338c3230f7c3df03b033
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 22479981207
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1c0c40f10000c0000c70f1
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffccec0cf03f303bc0e00f703d30c8cce
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 22607845207
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf10000031c0c7cf1
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ffcce30cbc0e333b033
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 22671845207
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf10000031c0c7cf1
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0cf03f03ff033f038ccef338c33
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 22799909207
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7fc000c4331f3003c000000c03300fc0
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c803230c8f320c34f0d0fc4ff1ffc7f0d
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccfceff38033fc38cce0038c0ef03bcce
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcfcf03fcccc0f3c3cf33f
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
