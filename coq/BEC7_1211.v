(* BEC7_1211.v — 12 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1211) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1211_00 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RG_1LE1RC_1LF1RE_0RD0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0RD0LG_1RE1LC_1RF1LE_0LD0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1211_01 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LC1LA_0RE---_1LF1RE_1RA1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_0RC1RA_0LE---_1RF1LE_1LA1RA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1211_02 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RF0LD_1LE---_1LC1LA_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1211_03 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_1RE1RB_0RF1RA_1LD1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_1LE1LB_0LF1LA_1RD1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1211_04 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RF1RD_1RC1LE_1LD0LE_1RA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LF1LD_1LC1RE_1RD0RE_1LA0LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E D [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1211_05 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1LB_0RB0LD_0RF1RE_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1RB_0LB0RD_0LF1LE_1RC0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1211_06 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0RE0LD_1LC1RF_0RG0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0LE0RD_1RC1LF_0LG0RE_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1211_07 : ~halts (TM_from_str "1RB1RG_1RC0LG_1LD0RB_0RF0LE_0LD1LC_---1RA_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RG_1RD0LB_0LF0RE_0RD1RC_---1LA_0LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1211_08 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_0RD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1211_09 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RF_1LE---_1RG1LF_1LE0LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1211_10 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_0RC1LE_1RC0LE_1RA1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_0LC1RE_1LC0RE_1LA1LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1211_11 : ~halts (TM_from_str "1RB1RG_1RC1RF_0RD0RF_0LD1LE_---0LA_1LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_0LD0LF_0RD1RE_---0RA_1RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.
