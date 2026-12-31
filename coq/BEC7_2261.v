(* BEC7_2261.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2261) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_00 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1RE_0RG1RF_1RB0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1LE_0LG1LF_1LB0RD_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_01 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1RE_1RB1RF_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1LE_1LB1LF_0RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_02 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1RF_---1RF_1RB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1LF_---1LF_1LB0LG_0LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_03 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1RG_---1RF_1RB0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1LG_---1LF_1LB0RD_0LG0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_04 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1RG_---1RF_1RB0LD_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1LG_---1LF_1LB0RD_0LG0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_05 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LD0LA_0RG1RF_1RB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RD0RA_0LG1LF_1LB0RC_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_06 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LD0LA_0RG1RF_1RB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RD0RA_0LG1LF_1LB0LB_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_07 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LD0LA_1RB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RD0RA_1LB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_08 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LD0LA_1RB1RF_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RD0RA_1LB1LF_1LB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2261_09 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0LA_1LB0RE_1RF0RF_1LC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD0RA_1RB0LE_1LF0LF_1RC0LG_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_10 : ~halts (TM_from_str "1RB0LA_0RC0LF_0LD1RF_0RE0RA_1LE0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_0RD1LF_0LE0LA_1RE0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_11 : ~halts (TM_from_str "1RB0LA_0RC0LF_0LD1RF_0RE0RA_1LF---_1LA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_0RD1LF_0LE0LA_1RF---_1RA1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_12 : ~halts (TM_from_str "1RB0LA_0RC0LF_0LD1RF_1RE1LA_1LD0RA_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_0RD1LF_1LE1RA_1RD0LA_---1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2261_13 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD---_1LE1RF_1LA0LB_1LG0RG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD---_1RE1LF_1RA0RB_1RG0LG_0LD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_14 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD0RD_1LA1LE_1RF0RA_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD0LD_1RA1RE_1LF0LA_---1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_15 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1LE_1LA0RA_0RE1RF_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1RE_1RA0LA_0LE1LF_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_16 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RD_1LA1RE_0LF0RG_1RA0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LD_1RA1LE_0RF0LG_1LA0LE_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_17 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RE_1LA0LE_1RF0RD_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LE_1RA0RE_1LF0LD_0LG1LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_18 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RE_1LA0LF_0RG0RD_1RE1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LE_1RA0RF_0LG0LD_1LE1LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_19 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_0LE0RA_---1RF_1LA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_0RE0LA_---1LF_1RA1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_20 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_0LE0RA_1LA1RE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_0RE0LA_1RA1LE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_21 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_0RE0RA_1LA1LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_0LE0LA_1RA1RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_22 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_1LE0RA_---0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_1RE0LA_---0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_23 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_1LE0RA_---0LA_1RB1RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_1RE0LA_---0RA_1LB1LG_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2261_24 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_1LE0RA_1RC0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_1RE0LA_1LC0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
