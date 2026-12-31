(* BEC7_2259.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2259) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_00 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_0RG1RF_1RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_0LG1LF_1LB0RC_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_01 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_1RB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_1LB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_02 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_03 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_1RB1RF_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_1LB1LF_0RD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_04 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_1RB1RF_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_1LB1LF_1RB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_05 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_1RF0LC_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_1LF0RC_0RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_06 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_1RF0LC_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_1LF0RC_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_07 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_1RF0LC_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_1LF0RC_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_08 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RE_0LE1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LE_0RE1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_09 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RE_1RB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LE_1LB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_10 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RE_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LE_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_11 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RE_1RB1RF_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LE_1LB1LF_0RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_12 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RE_1RB1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LE_1LB1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_13 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RE_1RB1RF_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LE_1LB1LF_1LB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_14 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RF_---1RF_1RB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LF_---1LF_1LB0LG_0LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_15 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RF_1RB1RF_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LF_1LB1LF_1LB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_16 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RF_1RF0LC_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LF_1LF0RC_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_17 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RG_---1RF_1LB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LG_---1LF_1RB0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_18 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RG_---1RF_1RB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LG_---1LF_1LB0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_19 : ~halts (TM_from_str "1RB0LA_0RC0LE_0LD1RE_1RE1LA_1LD1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_0RD1LE_1LE1RA_1RD1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_20 : ~halts (TM_from_str "1RB0LA_0RC0LE_0LD1RG_1LE0RA_1LA1RF_1RB0RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_0RD1LG_1RE0LA_1RA1LF_1LB0LD_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_21 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD0LE_1LA0RA_0RF1RG_1RE---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD0RE_1RA0LA_0LF1LG_1LE---_1LC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_22 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1LE_1LA1RE_0RD1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1RE_1RA1LE_0LD1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_23 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_0LC---_1LA1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_0RC---_1RA1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2259_24 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_0LD1RE_1LA1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_0RD1LE_1RA1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
