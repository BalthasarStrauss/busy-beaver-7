(* BEC7_2263.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2263) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_00 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RE_1LA1RE_1RF0LC_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LE_1RA1LE_1LF0RC_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2263_01 : ~halts (TM_from_str "1RB0LA_0RC0RE_1RD0LA_1LD0LE_1RF0RF_1LA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1LD0RA_1RD0RE_1LF0LF_1RA0LG_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2263_02 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RD_1LA1RE_0RF0RG_0LA1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LD_1RA1LE_0LF0LG_0RA1RA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2263_03 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RD_1LA1RE_1RB0RE_1RG1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LD_1RA1LE_1LB0LE_1LG1RA_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_04 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA---_0RB1RF_1RB0LG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA---_0LB1LF_1LB0RG_1RC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_05 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA---_0RB1RF_1RG0LC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA---_0LB1LF_1LG0RC_0LC0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_08 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA1RE_0RG1RF_1RB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA1LE_0LG1LF_1LB0RC_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_09 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA1RE_0RG1RF_1RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA1LE_0LG1LF_1LB0RC_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2263_10 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RD_1LA1RE_1RB0RF_---0RA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LD_1RA1LE_1LB0LF_---0LA_0RE1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_11 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RD_1LA1RE_1RF0RB_0RC0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LD_1RA1LE_1LF0LB_0LC0RD_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA---_1LC1RF_1RB0RB_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA---_1RC1LF_1LB0LB_1LB0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2263_13 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_---1RF_0LF0RD_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_---1LF_0RF0LD_0RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2263_14 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_---1RF_0RG0RD_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_---1LF_0LG0LD_0RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2263_15 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_---1RF_1RB0RD_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_---1LF_1LB0LD_0RF1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_16 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_---1RF_1RB0RD_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_---1LF_1LB0LD_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_17 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_1LC1RF_1RB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_1RC1LF_1LB0LD_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2263_18 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RF_1LE1RF_---0LA_0RB1RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LF_1RE1LF_---0RA_0LB1LG_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2263_19 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0LA_1LB0RE_1RF0RF_1LC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD0RA_1RB0LE_1LF0LF_1RC0LG_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2263_20 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0LA_1LB1RE_1RF0RE_0RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD0RA_1RB1LE_1LF0LE_0LG---_0RC1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2263_21 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0LA_1LE1RF_0LC1LA_1RG0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD0RA_1RE1LF_0RC1RA_1LG0LF_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2263_22 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RD_1LA1RE_1LB1RF_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LD_1RA1LE_1RB1LF_1LB0LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2263_23 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RD_1LA1RE_1LB1RF_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LD_1RA1LE_1RB1LF_1LB0LG_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2263_24 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RD_1LA1RE_1LD1RF_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LD_1RA1LE_1RD1LF_1LB0LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.
