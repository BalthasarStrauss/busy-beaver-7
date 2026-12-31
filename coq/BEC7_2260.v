(* BEC7_2260.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2260) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_00 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_0RD1LE_1LA1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_0LD1RE_1RA1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_01 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA---_---1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA---_---1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_02 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA---_0RG1RF_1RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA---_0LG1LF_1LB0RC_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_03 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA---_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA---_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_04 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA---_1RB1RF_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA---_1LB1LF_1LB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_05 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_---1RF_0LG0RD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_---1LF_0RG0LD_1LA0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2260_06 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_---1RF_0RG0RD_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_---1LF_0LG0LD_0RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_07 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_---1RF_1RB0LG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_---1LF_1LB0RG_0LD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_08 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_---1RF_1RG0RD_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_---1LF_1LG0LD_0LC0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_09 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_---1RF_1RG0RD_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_---1LF_1LG0LD_1RD0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_10 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_0LD1RF_1RB0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_0RD1LF_1LB0LG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_11 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_0LD1RF_1RB0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_0RD1LF_1LB0LG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_12 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_0RD1RF_1RB0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_0LD1LF_1LB0LG_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_13 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RB_1RA1RF_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LB_1LA1LF_1RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_14 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RF_0LD1RF_1RB0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LF_0RD1LF_1LB0LG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_15 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RF_0RD1RF_1RB0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LF_0LD1LF_1LB0RG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_16 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RG_---1RF_1RB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LG_---1LF_1LB0LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_17 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RG_---1RF_1RB1RD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LG_---1LF_1LB1LD_0RC0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_18 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RG_---1RF_1RB1RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LG_---1LF_1LB1LG_0LA0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_19 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RG_0RF1RF_1RB0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LG_0LF1LF_1LB0LD_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_20 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RG_1RB1RF_0LC0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LG_1LB1LF_0RC0LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_21 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1LC_---1RF_1RB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1RC_---1LF_1LB0LG_0LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_22 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1LE_0RG1RF_1RB0RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1RE_0LG1LF_1LB0LD_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_23 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1RA_1RB1RF_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1LA_1LB1LF_0RD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2260_24 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1RE_0RG1RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1LE_0LG1LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
