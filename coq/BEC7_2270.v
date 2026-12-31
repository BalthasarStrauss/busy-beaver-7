(* BEC7_2270.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2270) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA---_0RA---_1RG0LB_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA---_0LA---_1LG0RB_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA---_0RA---_1RG1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA---_0LA---_1LG1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA---_0RA0RD_1RG0LC_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA---_0LA0LD_1LG0RC_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_03 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA1LC_0RA---_1LD1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA1RC_0LA---_1RD1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA1RA_0RA---_1RA1RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA1LA_0LA---_1LA1LG_0RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_05 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA1RA_0RA---_1RG0LB_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA1LA_0LA---_1LG0RB_0RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_06 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LD0LA_0RA---_1LB1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RD0RA_0LA---_1RB1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_07 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LD0LA_0RA---_1RA1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RD0RA_0LA---_1LA1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_08 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LD0LA_0RA---_1RG0LB_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RD0RA_0LA---_1LG0RB_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_09 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LD0LA_0RA---_1RG1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RD0RA_0LA---_1LG1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RC_1LE---_0RF0LE_0RG1RA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LC_1RE---_0LF0RE_0LG1LA_0RC1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RD_1LA1LE_1RB0RG_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LD_1RA1RE_1LB0LG_1RB1LE_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_12 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RD_1LA1LE_1RB0RG_1LB1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LD_1RA1RE_1LB0LG_1RB1LE_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_13 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RD_1LA1LE_1RB0RG_1RA1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LD_1RA1RE_1LB0LG_1LA1LE_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_14 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RD_1LA1LE_1RB0RG_1RE0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LD_1RA1RE_1LB0LG_1LE0RB_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_15 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RD_1LA1LE_1RB0RG_1RE1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LD_1RA1RE_1LB0LG_1LE1LE_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_16 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RE_1LA---_1RB1LA_1RA0RG_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LE_1RA---_1LB1RA_1LA0LG_0RF1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_17 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RE_1LA---_1RB1LA_1RE0RG_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LE_1RA---_1LB1RA_1LE0LG_0RF1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_18 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RE_1LA---_1RB1LE_1RA0RG_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LE_1RA---_1LB1RE_1LA0LG_0RF1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2270_19 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RE_1LA---_1RB1LE_1RE0RG_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LE_1RA---_1LB1RE_1LE0LG_0RF1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2270_20 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RE_1LA1RG_1LE0RB_---1RD_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LE_1RA1LG_1RE0LB_---1LD_1RB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2270_21 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1LE_1LA1RF_0RD---_1RD1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1RE_1RA1LF_0LD---_1LD1LG_1LE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2270_22 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1RF0RG_0RC0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1LF0LG_0LC0RD_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2270_23 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1RF0RG_1LG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1LF0LG_1RG0RD_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
