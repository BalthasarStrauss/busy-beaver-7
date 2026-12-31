(* BEC7_2256.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2256) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_00 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA0RE_1RG1RF_1RG0RD_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LE_1RA0LE_1LG1LF_1LG0LD_0LC0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=110 *)
Lemma bec7_2256_01 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LF_1LD1LE_0LA0RA_1RF1RG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RF_1RD1RE_0RA0LA_1LF1LG_0LE0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [0] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2256_02 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LF_1LD1LE_0LA0RA_1RF1RG_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RF_1RD1RE_0RA0LA_1LF1LG_1RF0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_03 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LD1RD_1LB1RE_1RF0RG_0RC0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RA_1RD1LD_1RB1LE_1LF0LG_0LC0RD_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_04 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LD1RD_1LB1RE_1RF0RG_1LG0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RA_1RD1LD_1RB1LE_1LF0LG_1RG0RD_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_05 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LD1RD_1LB1RE_1RF0RG_1LG1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RA_1RD1LD_1RB1LE_1LF0LG_1RG1LF_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_06 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LD1RE_1LB0RB_---1RF_1LG0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RA_1RD1LE_1RB0LB_---1LF_1RG0LD_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_07 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LD1RE_1LB0RG_---1RF_1RG0RD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RA_1RD1LE_1RB0LG_---1LF_1LG0LD_0LC0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_08 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA---_1RB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA---_1LB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_09 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA---_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA---_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_10 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA---_1RB1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA---_1LB1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_11 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA---_1RB1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA---_1LB1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_12 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0LC_1RB1RF_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0RC_1LB1LF_1RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_13 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0LF_1RB0RD_1RG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0RF_1LB0LD_1LG0LA_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_14 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0LF_1RB0RD_1RG0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0RF_1LB0LD_1LG0LE_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_15 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0RA_1RG1RF_1LB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0LA_1LG1LF_1RB0LD_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_16 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0RA_1RG1RF_1RB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0LA_1LG1LF_1LB0LD_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_17 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0RA_1RG1RF_1RB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0LA_1LG1LF_1LB0LD_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_18 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0RD_1RB1RF_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0LD_1LB1LF_0RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_19 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0RG_0LE1RF_1RB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0LG_0RE1LF_1LB0LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_20 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0RG_1RB1RF_0LF0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0LG_1LB1LF_0RF0LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_21 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1LB_1RB1RF_1RG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1RB_1LB1LF_1LG0LF_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_22 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1LF_1RB0RD_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1RF_1LB0LD_1LF0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_23 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1LF_1RB0RD_1RF0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1RF_1LB0LD_1LF0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2256_24 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1LF_1RB0RD_1RG0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1RF_1LB0LD_1LG0LE_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
