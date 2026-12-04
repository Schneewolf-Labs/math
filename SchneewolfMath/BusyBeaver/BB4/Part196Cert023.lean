import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1900M : Machine 4 := unpackMachine4 5621447357
noncomputable def c1900tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040006e6328101dd9dcf2a15476773ca8575d9dcf2a00775b73ca8551d6dcf2a0000677318000000000600000337318000016dce0715d75b73ca8
noncomputable def c1900tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1caeee79db900000194e09caeee76db9000fb9e76e5caa6e79db901fa005b6e5cae8016db901dc00236a4003ee6cdb972a8005b6e5caa6e76db9
noncomputable def c1900tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115802753) c1900tlll c1900tllr
noncomputable def c1900tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ae54edbed23b953cefb4bae502dbed23b953b6fb4a8e54edbed2000e046fae8ee502dbed200013814e080004d9b99e00013cee67a8e502dbed2
noncomputable def c1900tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28e54f3b9f6eb953cee7da8e54edb9f6eb953b6e7d8ee54f3b9f6a3940b6e7dbae502db9f6eb953cefb4800382db9f63b940b6e7d8ee54edb9f6
noncomputable def c1900tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810333871826) c1900tlrl c1900tlrr
noncomputable def c1900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80106370) c1900tll c1900tlr
noncomputable def c1900trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x551d9dceccc07733736433f5c0002c8d5473373b33551d6dceccc0038003717000fb98dc5c0775b7350f01dc000143c077337350f01dd9dcd43c003ee70717
noncomputable def c1900trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ae54edba4f3b953cee93fae502dba4f3b953b6e93e8e54edba4feb95366e93cee502dba4f01dd9dcd90cee54d9ba4fa395366e93e8e502dba4f
noncomputable def c1900trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32039712323) c1900trll c1900trlr
noncomputable def c1900trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15473373567575ccdcd59d5d75b73b5b551d9dced6d5d76773b5b551ccdced6d5d73373b5beb953cee93d5470000b5b575c0002d6d5475b73b5b
noncomputable def c1900trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1caa6e7976f72bbb9e5dbdcae801676f72a9b9d9dbdcaeee7676f01fa0021dbdcaa6e6c76f575d6dcd59d5476773567575d9dcd59dcaa001676f
noncomputable def c1900trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462263821671) c1900trrl c1900trrr
noncomputable def c1900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810333870671) c1900trl c1900trr
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394755) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9e773b6c16dcd9bdcf3b9d800b6773b6e6cdcf7386e6c0011b98c0018000), (unpackWindows 11 3 5 0xe57407eb954575caa3807775caa39477280038000), c1900t⟩
theorem c1900tlll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlll.values = true := by
  decide +kernel
theorem c1900tllr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tllr.values = true := by
  decide +kernel
theorem c1900tll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115802753) c1900tlll c1900tllr (by decide +kernel) c1900tlll_closed c1900tllr_closed
theorem c1900tlrl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlrl.values = true := by
  decide +kernel
theorem c1900tlrr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlrr.values = true := by
  decide +kernel
theorem c1900tlr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810333871826) c1900tlrl c1900tlrr (by decide +kernel) c1900tlrl_closed c1900tlrr_closed
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80106370) c1900tll c1900tlr (by decide +kernel) c1900tll_closed c1900tlr_closed
theorem c1900trll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trll.values = true := by
  decide +kernel
theorem c1900trlr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trlr.values = true := by
  decide +kernel
theorem c1900trl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32039712323) c1900trll c1900trlr (by decide +kernel) c1900trll_closed c1900trlr_closed
theorem c1900trrl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trrl.values = true := by
  decide +kernel
theorem c1900trrr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trrr.values = true := by
  decide +kernel
theorem c1900trr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462263821671) c1900trrl c1900trrr (by decide +kernel) c1900trrl_closed c1900trrr_closed
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810333870671) c1900trl c1900trr (by decide +kernel) c1900trl_closed c1900trr_closed
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394755) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 5621447397
noncomputable def c1901tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56d97cc6ea15b65331ba801d97cc6ea15265f31ba800014cc5c700765331ba800000000600000533118000017cc46015265331ba8
noncomputable def c1901tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18adc5d4cb162b600532c4003c5d4cb162a517532c58a90014cb10001988ca0400045c828101d800232a407d8014cb1
noncomputable def c1901tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1901tlll c1901tllr
noncomputable def c1901tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x93140a6772800046f989e000e04676c8ec50299dca00011194e08000390538262a598df2c58ade637cb100000194e080003a9989e
noncomputable def c1901tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24c502998eedb151be772800382998ee3b140a663b8ec546f9dca3b14ea6772a4c53a99dcadb14ea6772a4c546f9dca
noncomputable def c1901tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763736255946) c1901tlrl c1901tlrr
noncomputable def c1901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046707377) c1901tll c1901tlr
noncomputable def c1901trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d94cc543cec50000403000198b900c076000050f3b151be63ba4c546f98ee3b14ea663ba4c53a998eedb14ea663bb6c546f98ee
noncomputable def c1901trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec53a999473b140a6651e4c50299947db140a6651cfb60000a23000e000d85c003e623617000f172185c076662ea23
noncomputable def c1901trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31775200527) c1901trll c1901trlr
noncomputable def c1901trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1526533155f56d8000294d526662ea5356d998ba94f6c546f9947db14ea6651cec546f994793151be651d5260000a53
noncomputable def c1901trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ade63766762a5175199d8adc5d466762a598dd99d8a9001466754997cc557d5b65f3155f01f6002199d8ad8014667
noncomputable def c1901trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1492051498335) c1901trrl c1901trrr
noncomputable def c1901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2526844393799) c1901trl c1901trr
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763736254702) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x237cba99053398de2ea0014be634cc731745c80011988c0018000), (unpackWindows 11 3 5 0xc56c07db15256d8a9300766d8a931476280038000), c1901t⟩
theorem c1901tlll_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlll.values = true := by
  decide +kernel
theorem c1901tllr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tllr.values = true := by
  decide +kernel
theorem c1901tll_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1901tlll c1901tllr (by decide +kernel) c1901tlll_closed c1901tllr_closed
theorem c1901tlrl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlrl.values = true := by
  decide +kernel
theorem c1901tlrr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlrr.values = true := by
  decide +kernel
theorem c1901tlr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763736255946) c1901tlrl c1901tlrr (by decide +kernel) c1901tlrl_closed c1901tlrr_closed
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046707377) c1901tll c1901tlr (by decide +kernel) c1901tll_closed c1901tlr_closed
theorem c1901trll_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trll.values = true := by
  decide +kernel
theorem c1901trlr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trlr.values = true := by
  decide +kernel
theorem c1901trl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31775200527) c1901trll c1901trlr (by decide +kernel) c1901trll_closed c1901trlr_closed
theorem c1901trrl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trrl.values = true := by
  decide +kernel
theorem c1901trrr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trrr.values = true := by
  decide +kernel
theorem c1901trr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1492051498335) c1901trrl c1901trrr (by decide +kernel) c1901trrl_closed c1901trrr_closed
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2526844393799) c1901trl c1901trr (by decide +kernel) c1901trl_closed c1901trr_closed
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763736254702) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 5621447477
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33fc0030c3fb00033003c00f10c3c8c031000c003fc3c0c403f2
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 5621447497
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33fc0030c3fb00033003c00f10c3c8c031000c003fc3c0c403f2
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 5621447537
noncomputable def c1904tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1dca05b73cb072bae9e773ca8533ae9e773ca85328e9e773ca8533ae05b73ca872a8e9e773ca801fae9e773ca801fae05b73ca872a8e05b73ca85328e05b73ca80000005b7389c000000000018000000b6e7118000000cee71180000009e77389c72bae05b73ca8
noncomputable def c1904tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x72994b6e79db9a3954b6e79db9eb954b6e79db9eb95d00016db9000fd00016db9a395d00016db97299d00016db9eb95400016db9000eecee79da9a395400016db9000ee00008da9000000000328100000dce23281000eeb6e79da97299400016db9
noncomputable def c1904tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32756079213744) c1904tlll c1904tllr
noncomputable def c1904tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x551ca002dbed2000070011beba00007dcf3beba0000000065382eb95dcee79db97299dcee79db9000009c465382000fdcee79db9eb954cee79db972994cee79db97299db6e79db9a395db6e79db9eb95db6e79db9a3954cee79db9a395dcee79db9
noncomputable def c1904tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x575ca002db9f6651ca002db9f63f5ca002db9f600007002db9f6675cadcf3bed23b94cdcf3bed2551ca002db9f63f5cadcf3bed2551cadcf3bed2651cadcf3bed2675ca002dbed23f5ca002dbed2575ca002dbed23b94c002dbed2575cadcf3bed2
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1778777888505554) c1904tlrl c1904tlrr
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1089695358393) c1904tll c1904tlr
noncomputable def c1904trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1dca05b7364700007dce2371701fae00000b23000eecee7150f000ee0000050f000eeb6e7150f00007000037173b94cdcf3b9f6575cadcf3b9f6675cadcf3b9f6651cadcf3b9f63b94c002db9f600007dcf3b9f6551cadcf3b9f63f5cadcf3b9f601dca00000403
noncomputable def c1904trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x72bae00000b5b72a8e00000b5b5328e00000b5b675cadcf3ba4f3f5cadcf3ba4f575cadcf3ba4f3b94cdcf3ba4f551cadcf3ba4f675ca002dba4f3b94c002dba4f3f5ca002dba4f551ca002dba4f651ca002dba4f575ca002dba4f651cadcf3ba4f
noncomputable def c1904trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32756079212103) c1904trll c1904trlr
noncomputable def c1904trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xa395d0001676feb9540001676f729940001676f000fd0000876f72bae9e773567533ae9e773567a39540001676f5328e9e773567533ae05b7356772a8e9e77356701fae05b7356772a8e05b735675328e05b7356772bae05b7356701fae9e773567
noncomputable def c1904trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x7299dcee7976fa395dcee7976feb95dcee7976f72994cee7976fa3954cee7976feb954cee7976f000fdcee7976feb95db6e7976f000fdb6e7976fa395db6e7976feb954b6e7976f7299d0001676fa3954b6e7976f72994b6e7976f7299db6e7976f
noncomputable def c1904trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4144458757138287) c1904trrl c1904trrr
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1464197300882267) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1818360307104246) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0xdcf3b002dbcee79b6e79000169e77305b73cee71b6e7100008dce230000300000), (unpackWindows 22 4 5 0x7299deb95da395d000fd72994eb954a3954533ae72bae01fae5328e72a8e000ee3b94c675ca575ca3f5ca651ca551ca01dca0000700000), c1904t⟩
theorem c1904tlll_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tlll.values = true := by
  decide +kernel
theorem c1904tllr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tllr.values = true := by
  decide +kernel
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32756079213744) c1904tlll c1904tllr (by decide +kernel) c1904tlll_closed c1904tllr_closed
theorem c1904tlrl_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tlrl.values = true := by
  decide +kernel
theorem c1904tlrr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tlrr.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1778777888505554) c1904tlrl c1904tlrr (by decide +kernel) c1904tlrl_closed c1904tlrr_closed
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1089695358393) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trll_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trll.values = true := by
  decide +kernel
theorem c1904trlr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trlr.values = true := by
  decide +kernel
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32756079212103) c1904trll c1904trlr (by decide +kernel) c1904trll_closed c1904trlr_closed
theorem c1904trrl_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trrl.values = true := by
  decide +kernel
theorem c1904trrr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trrr.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4144458757138287) c1904trrl c1904trrr (by decide +kernel) c1904trrl_closed c1904trrr_closed
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1464197300882267) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1818360307104246) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 5621447557
noncomputable def c1905tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15476773ca8651d9dcf2a15d75b73ca8675d6dcf2a00776773ca801dd6dcf2a15475b73ca800000000600000677318000016dce2719475b73ca8
noncomputable def c1905tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1fa005b6e40770008da972a8005b6e5cca0016db90000000ca040006e63281675d9dcf2a00775b73cb001dd9dcf2c00006e71281
noncomputable def c1905tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500931112104) c1905tlll c1905tllr
noncomputable def c1905tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4f3b99e000e046fae8000006538200013194e080004e253827329b9e76e5caeee79db9733a005b6e4003ee79db972a9b9e76e5cceee79db9
noncomputable def c1905tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3940b6e7d8ee64f3bed2000e0b6e7d8ee502db9f63b953cefb4a8e54f3bed2a3940b6fb4bae502dbed23b980b6fb4bae54f3bed2
noncomputable def c1905tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023547391698) c1905tlrl c1905tlrr
noncomputable def c1905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970987429305) c1905tll c1905tlr
noncomputable def c1905trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003717000fb98dc5c077000050f01dd6dcd43c077677350feb953cee7d8ee64f3b9f63b980b6e7d8ee54f3b9f6a3953cee7d8ee50000403
noncomputable def c1905trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb953cee93cee602dba4f3b953cee93e8e54f3ba4f3b940b6e93e8e502dba4f3f5c0002c8c0775b7364701dd9dcd91fae502dba4f
noncomputable def c1905trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055332119) c1905trll c1905trlr
noncomputable def c1905trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x651d9dcd59d5d75b73567675d6dcd59d5476773567675c0002d6d5475b73567551c0002d6d9470000b5b575c0002d6d9475b73567
noncomputable def c1905trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x733bb9e5dbdcaa6e7976f7329b9e5dbdcaeee7976f73280059dbdcae801676f675d9dcd59c07e800876f72a80059dbdcce801676f
noncomputable def c1905trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500931110247) c1905trrl c1905trrr
noncomputable def c1905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023895910991) c1905trl c1905trr
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047204366838) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x13cec16dee79002d9dcedb9ee710011b98c0018000), (unpackWindows 16 3 5 0x733ae57407eb99472a8ceb95d7328e551c03b8ee675caa39477280038000), c1905t⟩
theorem c1905tlll_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlll.values = true := by
  decide +kernel
theorem c1905tllr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tllr.values = true := by
  decide +kernel
theorem c1905tll_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500931112104) c1905tlll c1905tllr (by decide +kernel) c1905tlll_closed c1905tllr_closed
theorem c1905tlrl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlrl.values = true := by
  decide +kernel
theorem c1905tlrr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlrr.values = true := by
  decide +kernel
theorem c1905tlr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023547391698) c1905tlrl c1905tlrr (by decide +kernel) c1905tlrl_closed c1905tlrr_closed
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970987429305) c1905tll c1905tlr (by decide +kernel) c1905tll_closed c1905tlr_closed
theorem c1905trll_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trll.values = true := by
  decide +kernel
theorem c1905trlr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trlr.values = true := by
  decide +kernel
theorem c1905trl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055332119) c1905trll c1905trlr (by decide +kernel) c1905trll_closed c1905trlr_closed
theorem c1905trrl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trrl.values = true := by
  decide +kernel
theorem c1905trrr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trrr.values = true := by
  decide +kernel
theorem c1905trr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500931110247) c1905trrl c1905trrr (by decide +kernel) c1905trrl_closed c1905trrr_closed
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023895910991) c1905trl c1905trr (by decide +kernel) c1905trl_closed c1905trr_closed
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047204366838) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 5621447597
noncomputable def c1906tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56d97cc6ea15b65331ba801d97cc6ea15265f31ba800014cc5e700765331ba800000000600000533118000017cc46015265331ba8
noncomputable def c1906tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18adc5f4cb162b600532c4003c5f4cb162a517d32c58a90014cb10001988ca0400045e828101d800232a407d8014cb1
noncomputable def c1906tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1906tlll c1906tllr
noncomputable def c1906tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x93140a6772800046f989e000e04676c8ec50299dca00011194e080003d0538262a598df2c58ade637cb100000194e080003e9989e
noncomputable def c1906tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24c502998eedb151be772800382998ee3b140a663b8ec546f9dca3b14fa6772a4c53e99dcadb14fa6772a4c546f9dca
noncomputable def c1906tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763736255946) c1906tlrl c1906tlrr
noncomputable def c1906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046707377) c1906tll c1906tlr
noncomputable def c1906trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d94cc543cec50000403000198bd00c076000050f3b151be63ba4c546f98ee3b14fa663ba4c53e998eedb14fa663bb6c546f98ee
noncomputable def c1906trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec53e999473b140a6651e4c50299947db140a6651cfb60000a23000e000d85c003e623617000f17a185c076662fa23
noncomputable def c1906trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31775200527) c1906trll c1906trlr
noncomputable def c1906trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1526533155f56d8000294d526662fa5356d998be94f6c546f9947db14fa6651cec546f994793151be651d5260000a53
noncomputable def c1906trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ade63766762a517d199d8adc5f466762a598dd99d8a9001466754997cc557d5b65f3155f01f6002199d8ad8014667
noncomputable def c1906trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1492051498335) c1906trrl c1906trrr
noncomputable def c1906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2526848588103) c1906trl c1906trr
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763736254702) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x237cbe99053398de2fa0014be634cc7317c5e80011988c0018000), (unpackWindows 11 3 5 0xc56c07db15256d8a9300766d8a931476280038000), c1906t⟩
theorem c1906tlll_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tlll.values = true := by
  decide +kernel
theorem c1906tllr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tllr.values = true := by
  decide +kernel
theorem c1906tll_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1906tlll c1906tllr (by decide +kernel) c1906tlll_closed c1906tllr_closed
theorem c1906tlrl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tlrl.values = true := by
  decide +kernel
theorem c1906tlrr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tlrr.values = true := by
  decide +kernel
theorem c1906tlr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763736255946) c1906tlrl c1906tlrr (by decide +kernel) c1906tlrl_closed c1906tlrr_closed
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046707377) c1906tll c1906tlr (by decide +kernel) c1906tll_closed c1906tlr_closed
theorem c1906trll_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trll.values = true := by
  decide +kernel
theorem c1906trlr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trlr.values = true := by
  decide +kernel
theorem c1906trl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31775200527) c1906trll c1906trlr (by decide +kernel) c1906trll_closed c1906trlr_closed
theorem c1906trrl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trrl.values = true := by
  decide +kernel
theorem c1906trrr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trrr.values = true := by
  decide +kernel
theorem c1906trr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1492051498335) c1906trrl c1906trrr (by decide +kernel) c1906trrl_closed c1906trrr_closed
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2526848588103) c1906trl c1906trr (by decide +kernel) c1906trl_closed c1906trr_closed
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763736254702) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 5624695217
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c803f2033c403cd0c3c8cf313fcc4c031000c00f303c0c400f1
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf00f33c3cff0fc0f0fc3c30f3fb0003f000cc00f
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
