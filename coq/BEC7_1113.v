(* BEC7_1113.v — 8 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1113) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1113_00 : ~halts (TM_from_str "1RB1RG_1LC1LB_---0LD_1LE0LD_1RF1LD_1RA0RF_1RE0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1113_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE0RG_0RF0RD_1LC---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1LE0LG_0LF0LD_1RC---_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1113_02 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1RD1RE_1LF1LA_1RF1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1LD1LE_1RF1RA_1LF1RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1113_03 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0LD1LE_1RA1RF_1LD0RF_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0RD1RE_1LA1LF_1RD0LF_0LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1113_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LC---_1LF1LB_1RG1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1113_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RC_0LD0LE_0RA0LF_1LE---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LC_0RD0RE_0LA0RF_1RE---_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1113_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_0RE0LD_0LC0RF_1LA---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_0LE0RD_0RC0LF_1RA---_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1113_07 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1RC_0RE0LD_1RF0LB_0LE0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD1LC_0LE0RD_1LF0RB_0RE0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.
