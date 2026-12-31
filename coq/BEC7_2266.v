(* BEC7_2266.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2266) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LE_0RG1RF_1LB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RE_0LG1LF_1RB0LD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_---0RD_1RG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_---0LD_1LG0LA_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_---1RF_0LD0RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_---1LF_0RD0LG_0LC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RB_1LD1RF_1RB0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LB_1RD1LF_1LB0LG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_0LD1RF_1RB0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_0RD1LF_1LB0LG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_---1RF_1RB1RD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_---1LF_1LB1LD_0RC0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LB_0RD1RF_1RE0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RB_0LD1LF_1LE0LG_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LF_1RB0RD_1RG0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RF_1LB0LD_1LG0LE_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RA_0LD1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LA_0RD1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RC_0LE1RF_1RG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LC_0RE1LF_1LG0LF_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RC_1RG1RF_1RG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LC_1LG1LF_1LG0LF_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_0RD1RF_1RE0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_0LD1LF_1LE0LG_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_---1RF_0LD0RG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_---1LF_0RD0LG_1RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_---1RF_0LF0RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_---1LF_0RF0LG_1RA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_---1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_---1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_---1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_---1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_0RG1RF_1RB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_0LG1LF_1LB0RC_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_0RG1RF_1RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_0LG1LF_1LB0RC_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_1LB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_1RB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_1RB1RF_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_1LB1LF_1RB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_1RB1RF_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_1LB1LF_1LB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LD0LA_1RF0LC_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RD0RA_1LF0RC_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0LD1RE_1LA0RA_---1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0RD1LE_1RA0LA_---1LG_0RG0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2266_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0LD1RE_1LA0RA_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0RD1LE_1RA0LA_---1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
