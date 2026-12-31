(* BEC7_2271.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2271) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2271_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RA_---0LB_1RG0LE_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LE_1RA0LA_---0RB_1LG0RE_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA1RG_---0RD_1RA1RA_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LE_1RA1LG_---0LD_1LA1LA_0LF0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=110 *)
Lemma bec7_2271_03 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD1LA_1LD1LE_0LA0RA_0RG0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD1RA_1RD1RE_0RA0LA_0LG0LE_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [0] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2271_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0RD0LA_1LE1LA_1LF1LA_1RD---_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0LD0RA_1RE1RA_1RF1RA_1LD---_1LF0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_05 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LE_1LA---_0RF---_1RB0RE_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0RE_1RA---_0LF---_1LB0LE_1RB1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_06 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LE_1LA---_0RF---_1RB0RE_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0RE_1RA---_0LF---_1LB0LE_1LA1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_07 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LE_1LA---_0RF---_1RB0RE_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0RE_1RA---_0LF---_1LB0LE_1LF0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_08 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LE_1LA---_0RF1LC_1RB0RE_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0RE_1RA---_0LF1RC_1LB0LE_1RE1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2271_09 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LE_1LA1LC_0RF---_1RB0RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0RE_1RA1RC_0LF---_1LB0LE_1RD1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_10 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LE_1LA1RG_0RF---_1RB0RE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0RE_1RA1LG_0LF---_1LB0LE_1LF0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_11 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LE_1LD0LA_0RF---_1RB0RE_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0RE_1RD0RA_0LF---_1LB0LE_1LA1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2271_12 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---0RF_0RD1RB_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---0LF_0LD1LB_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B A [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2271_13 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_0LB0RD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_0RB0LD_1LB0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2271_14 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1LB0RD_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1RB0LD_0LC0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2271_15 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1LB0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1RB0LD_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2271_16 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1LG0RD_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1RG0LD_0LC0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2271_17 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1LG0RD_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1RG0LD_1RD0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2271_18 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1RG0RD_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1LG0LD_1RD0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2271_19 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1RG0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1LG0LD_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2271_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_1RF0LC_1RB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_1LF0RC_1LB0LD_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_21 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RE_0RA1RF_1LB1RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LE_0LA1LF_1RB1LD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_22 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RE_0RA1RF_1RA1RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LE_0LA1LF_1LA1LD_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_23 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RG_---1RF_1LB1RD_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LG_---1LF_1RB1LD_0LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2271_24 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RG_---1RF_1RA1RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LG_---1LF_1LA1LD_0LA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.
