(* BEC7_2176.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2176) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2176_00 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LD0RD_1RF1LE_1LA0LG_0LC1RA_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2176_01 : ~halts (TM_from_str "1RB0LA_1LC0RB_1RD1LA_---1RE_1RF0LA_0LG0RD_0LE1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2176_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF1RB_0RC1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF1LB_0LC1LG_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2176_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LF1LA_1RB1RE_1RF0LD_1RD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RF1RA_1LB1LE_1LF0RD_1LD1LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2176_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LF1LA_1RB1RE_1RF1RF_1RD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RF1RA_1LB1LE_1LF1LF_1LD1LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2176_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_0RB1RE_1RF0RG_1RB1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_0LB1LE_1LF0LG_1LB1LF_---1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2176_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RA1RE_1LA0RF_---0RG_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LA1LE_1RA0LF_---0LG_1RC1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2176_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_0RB1RE_1RF0RC_1RB0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_0LB1LE_1LF0LC_1LB0RG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2176_08 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LD1RC_0LE0RE_1RF1RE_0LF1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_0RD1LC_0RE0LE_1LF1LE_0RF1RA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat C A [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2176_09 : ~halts (TM_from_str "1RB0LA_1LC1LA_1LF1LD_0RE1RG_1LC0RE_1RD0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RA_1RF1RD_0LE1LG_1RC0LE_1LD0LB_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2176_10 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LD1RC_0RF1RE_1RG0RD_1LF0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_1RD1LC_0LF1LE_1LG0LD_1RF0RA_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2176_11 : ~halts (TM_from_str "1RB0LA_1LC1LF_1LA1LD_0RE1RG_1LC0RE_1RD0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RF_1RA1RD_0LE1LG_1RC0LE_1LD0LB_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2176_12 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LD0LC_1RD0RE_0LF1RE_0RA1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LA_0RD0RC_1LD0LE_0RF1LE_0LA1RG_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2176_13 : ~halts (TM_from_str "1RB0LA_1LC1RA_0RD1LB_1LA0RE_1RC1RF_0RG0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LA_0LD1RB_1RA0LE_1LC1LF_0LG0LB_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=01 *)
Lemma bec7_2176_14 : ~halts (TM_from_str "1RB0LA_1LC1RB_1RD1LD_1LA0RE_0LG0RF_---1RG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LB_1LD1RD_1RA0LE_0RG0LF_---1LG_1LC0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E A [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2176_18 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA0RD_0RB0LE_1RD1RF_1RD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RA0LD_0LB0RE_1LD1LF_1LD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2176_19 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RE1LD_1LA0RG_1RD1RF_---1RA_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1LE1RD_1RA0LG_1LD1LF_---1LA_0RC1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2176_20 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RE1LD_1LA0RG_1RD1RF_---1RA_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1LE1RD_1RA0LG_1LD1LF_---1LA_0RG1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2176_21 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF1LD_1LA0RG_---1RF_1RD1RA_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1LF1RD_1RA0LG_---1LF_1LD1LA_0RC1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2176_22 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RG1LD_1LA0RD_0LG1RF_---1RA_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1LG1RD_1RA0LD_0RG1LF_---1LA_1RA1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2176_23 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RG1LD_1LA0RF_1RB0LB_0LC1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1LG1RD_1RA0LF_1LB0RB_0RC1LC_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2176_24 : ~halts (TM_from_str "1RB0LA_1LC1RF_0RD1LB_1LA0RE_1LD0RE_---1RG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LF_0LD1RB_1RA0LE_1RD0LE_---1LG_1LA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G A [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.
