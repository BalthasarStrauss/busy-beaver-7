(* BEC7_2262.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2262) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_00 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_1LE0RB_0LD0LA_---1RG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_1RE0LB_0RD0RA_---1LG_1LB1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_01 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_1LE0RF_---0LA_1RB1RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_1RE0LF_---0RA_1LB1LG_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_02 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD0LC_1LA1RE_1RB0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD0RC_1RA1LE_1LB0LF_1LG0LA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_04 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RD_1LA1RE_1RB0RF_---0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LD_1RA1LE_1LB0LF_---0LA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_05 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RD_1LA1RE_1RB0RF_---0RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LD_1RA1LE_1LB0LF_---0LA_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_06 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RD_1LA1RE_1RB0RF_---0RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LD_1RA1LE_1LB0LF_---0LG_1LB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_07 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RA_---1RF_0LF0RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LA_---1LF_0RF0LD_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_08 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RA_---1RF_0LG0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LA_---1LF_0RG0LD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_09 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RA_---1RF_0LG0RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LA_---1LF_0RG0LD_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_10 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RA_---1RF_1LB0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LA_---1LF_1RB0LD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_11 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RA_---1RF_1LB0RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LA_---1LF_1RB0LD_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_12 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RA_---1RF_1RB0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LA_---1LF_1LB0LD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_13 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RA_---1RF_1RB0RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LA_---1LF_1LB0LD_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_14 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RA_---1RF_1RB0RD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LA_---1LF_1LB0LD_0RE1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_15 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RA_---1RF_1RB0RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LA_---1LF_1LB0LD_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_16 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA0RE_1RB1RF_1LB0RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA0LE_1LB1LF_1RB0LD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_17 : ~halts (TM_from_str "1RB0LA_0RC0LG_1LD1RE_1LA1RG_0RD1RF_1LB0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RG_1RD1LE_1RA1LG_0LD1LF_1RB0LF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=111 *)
Lemma bec7_2262_18 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LA1LD_0RE1RF_1LE0LA_---1RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RA1RD_0LE1LF_1RE0RA_---1LG_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [0] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2262_19 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_---1RE_0RG1RF_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1RA_---1LE_0LG1LF_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2262_20 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_---1RE_0RG1RF_1LG1RB_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1RA_---1LE_0LG1LF_1RG1LB_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2262_21 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_---1RE_0RG1RF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1RA_---1LE_0LG1LF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2262_22 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1LE_1LA0RG_1LF---_1RG1LC_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1RE_1RA0LG_1RF---_1LG1RC_1RF1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_23 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RE_1LA0LE_1LC1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LE_1RA0RE_1RC1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2262_24 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RE_1LA---_1RG1RF_1LG0RB_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LE_1RA---_1LG1LF_1RG0LB_0LC0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
