import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2030M : Machine 4 := unpackMachine4 5909463217
noncomputable def c2030tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x154103208e5613789d031d8239584d6001d03208e5613781d031d8239584d60c7954000058234040c7550001608d01040c7608e56135874e5500001608d01040c7608e5613389d031d8239584ce00007400005823300000000000000c0000000208e5603001d031d8239584ce1d59540000582340
noncomputable def c2030tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x154274239584e5317954108e561394c401e74239584e5313954108e561394c5040c74000000e150001d08e561394c565504239584e5310000000000031405d5502400000050140c74e0000001404740c2400000050142740c8239584de279d03208e561378550409000000140400000239580c501
noncomputable def c2030tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 548598167970911096) c2030tlll c2030tllr
noncomputable def c2030tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x154103239584de7540c78a1608e56d8401d03239584de7541031d0058235956740c7a08e560a4d1d031d0058235956740c7401608d6551d031e8239582934c7565401608e54140c795005823950400001c01608e5414279d08e561394c679e74239584e53131d3950058239505040c7a08e560a4d
noncomputable def c2030tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x39541000000580996550400000160260000001608e560780000000003147020000009580c51c0801d0300000160261d031d0058233a55031d38000580a8d40c7560001602a34c74e28000015b8142740c8e561379d679d03239584de7531d58a0000056e06740c7401608ce95
noncomputable def c2030tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 548598180976320117) c2030tlrl c2030tlrr
noncomputable def c2030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 549003900766971185) c2030tll c2030tlr
noncomputable def c2030trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xe5509e56139674231e5509584e59d0800079e56139674274e5509584e59d0a740c7400001553a0000079584e59d09d595425613967421d031d00000554e9040c7a08e56d52a9d031e82395b54a9031d5800056d52a31d5500000058099031d3800056d52a1d031e82395b54a9040c7400001553a
noncomputable def c2030trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xc75540000000903395410000000240d6550400000009039d031e1608e56158740c7858239585641031e1608e5615801d03000000090340c74e1608e5615909e79e5613967429e79e79584e59d0954279e5613967427954279584e59d0801e79e5613967421e79e79584e59d09031d58582395856
noncomputable def c2030trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1609203322638133058) c2030trll c2030trlr
noncomputable def c2030trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x279d030582395d631e740c1608e5758d09d030582395d639e79d0823958313c79e74208e560c4f4279d0823958313c01d030582395d630079d0823958313c00001c00000d0170000078e5603405dd595400000010170001d0823958303dd3954000000101740c755000000405d54274208e560c4f
noncomputable def c2030trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x9e79e78e5613425cc7954001608d0971e79e78e5613425c01e79e39584d0975509e78e5613425d09e79e39584d0975954278e5613425c00079e39584d0973954278e5613425d541030000015d8331d59500000541bd031e5458239506f795410000160323de5509e39584d097
noncomputable def c2030trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 897594288794325103) c2030trrl c2030trrr
noncomputable def c2030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127543348825103) c2030trl c2030trr
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2185657592204845094) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x1608e50058230001608239588e56130000058e5603000003000000), (unpackWindows 41 4 6 0x9e79e74279e71e79e75509e70079e77954275954273954270001e79d031e41031e1d031e9d031d41031d1d031d40c75640c79540c75531d59531d3959e79d04279d01e79d05509d00079d031e55031d55075655074e5507954105954103954100001d040c74e9e740c42740c1e740c55040c00740c000007000000), c2030t⟩
theorem c2030tlll_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tlll.values = true := by
  decide +kernel
theorem c2030tllr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tllr.values = true := by
  decide +kernel
theorem c2030tll_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 548598167970911096) c2030tlll c2030tllr (by decide +kernel) c2030tlll_closed c2030tllr_closed
theorem c2030tlrl_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tlrl.values = true := by
  decide +kernel
theorem c2030tlrr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tlrr.values = true := by
  decide +kernel
theorem c2030tlr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 548598180976320117) c2030tlrl c2030tlrr (by decide +kernel) c2030tlrl_closed c2030tlrr_closed
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 549003900766971185) c2030tll c2030tlr (by decide +kernel) c2030tll_closed c2030tlr_closed
theorem c2030trll_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trll.values = true := by
  decide +kernel
theorem c2030trlr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trlr.values = true := by
  decide +kernel
theorem c2030trl_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1609203322638133058) c2030trll c2030trlr (by decide +kernel) c2030trll_closed c2030trlr_closed
theorem c2030trrl_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trrl.values = true := by
  decide +kernel
theorem c2030trrr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trrr.values = true := by
  decide +kernel
theorem c2030trr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 897594288794325103) c2030trrl c2030trrr (by decide +kernel) c2030trrl_closed c2030trrr_closed
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127543348825103) c2030trl c2030trr (by decide +kernel) c2030trl_closed c2030trr_closed
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2185657592204845094) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 5909479217
noncomputable def c2031tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab120000a06caa80b88b072920000a058aa80b88b0000000006000006fb218001dc02e36a1caa80b88b0
noncomputable def c2031tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72aa5c6d9d4ee51711b5555945c46d54003971beb90001d90ca058aa8000615b2aa0001856ac51711b55
noncomputable def c2031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2031tll c2031tlr
noncomputable def c2031trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ddbec943d556000048301dc000143d5560005c2600012194e08000637d91e3b940017098ee50000483
noncomputable def c2031trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x555802e15beac50005ae355940016b8ecab00b8547000fd90dc5d8ab00b854772ac02e151cee5637dacb
noncomputable def c2031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538199) c2031trl c2031trr
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc6fa5c6c05c6fb2000bd90c0018000), (unpackWindows 13 3 5 0x595672acc55acaab95562aa03b95562aca3b9556280038000), c2031t⟩
theorem c2031tll_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tll.values = true := by
  decide +kernel
theorem c2031tlr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlr.values = true := by
  decide +kernel
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2031tll c2031tlr (by decide +kernel) c2031tll_closed c2031tlr_closed
theorem c2031trl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trl.values = true := by
  decide +kernel
theorem c2031trr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trr.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538199) c2031trl c2031trr (by decide +kernel) c2031trl_closed c2031trr_closed
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 5909503217
noncomputable def c2032tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d070e7233100001e856587400004de8561d000021596140400000000c501000023603140400007a1585010079614de850001e57137a1400001e14de85000000863603000000000000c0000007236030000740015e84c1030900000501
noncomputable def c2032tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1031b78a70e8d1d055c4de2a14741585378a851d031e84e71b474154de853591d030a70e71b4741500578a8500741378a7154000715e8634100740578a715654154de8533995055e29c4ce6541515e853390001de29c8d04741515e85359
noncomputable def c2032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1995094565681) c2032tll c2032tlr
noncomputable def c2032trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d000000c0f1e541e8537958740c000009031e540a7137958740c00015e260001ce723950801d07a14de5600000a72360780000596147020000215851c0800000031470240c6d37a13a3400074de856950000180c51c0800007a18d81e
noncomputable def c2032trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x795c39c423c01e584e7108f1e540a70e55cc740c29c8db631d031e8636d8c79507a1395730074057a1556c00077a15901700741e856556c00078d80d0170074218d8303c00070000d0170001e1596405c01d04de8555b
noncomputable def c2032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1994780969999) c2032trl c2032trr
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 284889843256973) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 6 0x7a18ca7234de8457a185379c4de0057a139c70e71e29c86361c8d87a15a15967a14ca7137a138a70e4de28578a0001636030000c0000), (unpackWindows 6 3 6 0x794795000740740c0001c0000), c2032t⟩
theorem c2032tll_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tll.values = true := by
  decide +kernel
theorem c2032tlr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tlr.values = true := by
  decide +kernel
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1995094565681) c2032tll c2032tlr (by decide +kernel) c2032tll_closed c2032tlr_closed
theorem c2032trl_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032trl.values = true := by
  decide +kernel
theorem c2032trr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032trr.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1994780969999) c2032trl c2032trr (by decide +kernel) c2032trl_closed c2032trr_closed
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 284889843256973) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 5909511217
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca9969766572a6ca5d9940006603281000e5a5f2e4003b297cb901dd7652ea1ca48000281000000006000005f3018001dc02d2ea00000003281
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b954be670c0775f3050f000e000dc5c003e6037173b954bb2938ee5000048300010194e0800052f981e3b940016898077000050f
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14be594b9697bb2802d2f9852ec000b980c0018000), (unpackWindows 4 3 5 0x1dc77280038000), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 5909519217
noncomputable def c2034tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xc50140c7130000001404c71c4c0000005018d031c0055da7dc2340c70000569f701d031c0055da7dc0740c240000005018e340c00015a7dc078d030000569f7042340c00015a7dc0000740000569f300000000000000c00000001a7e15030000740c00015a7dc0740c70000569f70
noncomputable def c2034tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x740c00569f85c478d030015a7e1718d0319000005397638e340015a7e13100000700569f8504c71c4c0000157691e38d000569f84c4742340015a7e1318d08d000569f84c4000740015a7e13140c7130000003856340c64000000e150078d000569f84c508e340015a7e131
noncomputable def c2034tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 135379600641) c2034tlll c2034tllr
noncomputable def c2034tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x78d015a7e18cc8742340569f8633200740c000005689800000215031470200000015a7e15078000740569f863321d031900569f3a1638d03055da7e17140c71300015a29f478d03055da7e1718e340c00569f85c401d03055da7e17142340c15769f85c4000000000314702
noncomputable def c2034tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x742315a7e18d0878d08c569f8634200000715a7e18d0908e341769f863328e38d05da7e18cc800078c569f863428d08d05da7e18cc801e341769f863321d08d05da7e18cca38e340569f863321e38d015a7e18cc908e340569f863320001d05da7e18cc878e341769f86332
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2540650337647747890) c2034tlrl c2034tlrr
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1192612775221256561) c2034tll c2034tlr
noncomputable def c2034trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1c00000d0170001d0000000303c000741a7e150c0f40c71c000157693a340c70000015a4e40c71c000005693801d0300000009038e38e315a7e18d0878e38c569f863424238e315a7e18d0874238c569f863428e342315a7e18d0801e38c569f863428d08e315a7e18d08740c70000015a4e
noncomputable def c2034trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x8e340c00000e719c78d030000539c671e340c00000e719e340c70000039c4f00740c15a7e1654d08d030000039c678d031c00568a713c740c70015a7d33b1d031c00568a713d031c7000000133b40c71c00015a4cae340c7000000133b8d031c0000054cec740c70000039c4f
noncomputable def c2034trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2059524952087) c2034trll c2034trlr
noncomputable def c2034trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1d08d00055da31fe342340015768c7f4238d000015a31fe342340000568c7f1e38d000015a31fe38e340000568c7f0078d000015a31fe38d03000001596b42340c00015765ac78d03000001596b8e340c00014e719c01d030569f39c6742340c00000565ac742340000568c7f
noncomputable def c2034trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x42342315769f421e38d08c55da7d08700742315769f421d08e38c015a7d0878e38e300569f421c78d08c55da7d0878d08e300569f421c01e38c015a7d0871d08e300569f421d08d08c015a7d08700742300569f421c78d08c015a7d0878e342300569f421c78e38c015a7d087
noncomputable def c2034trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 132766392373383) c2034trrl c2034trrr
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1192612774863412327) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1192619120302515010) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 6 0x15a7e115769f00569f0055da00015a00015769f8540000057e1503000003000000), (unpackWindows 27 4 6 0x8e38e34238e31e38e38d08e31d08e30078e38e34234234231e34230074230001e340c71c8d031c1d031c8e38d04238d01e38d08d08d01d08d00078d00001d08e340c42340c1e340c00740c000007000000), c2034t⟩
theorem c2034tlll_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlll.values = true := by
  decide +kernel
theorem c2034tllr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tllr.values = true := by
  decide +kernel
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 135379600641) c2034tlll c2034tllr (by decide +kernel) c2034tlll_closed c2034tllr_closed
theorem c2034tlrl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlrl.values = true := by
  decide +kernel
theorem c2034tlrr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlrr.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2540650337647747890) c2034tlrl c2034tlrr (by decide +kernel) c2034tlrl_closed c2034tlrr_closed
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1192612775221256561) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trll_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trll.values = true := by
  decide +kernel
theorem c2034trlr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trlr.values = true := by
  decide +kernel
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2059524952087) c2034trll c2034trlr (by decide +kernel) c2034trll_closed c2034trlr_closed
theorem c2034trrl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trrl.values = true := by
  decide +kernel
theorem c2034trrr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trrr.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 132766392373383) c2034trrl c2034trrr (by decide +kernel) c2034trrl_closed c2034trrr_closed
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1192612774863412327) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1192619120302515010) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
