(* BEC7_2253.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2253) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2253_00 : ~halts (TM_from_str "1RB0LA_0LC0RA_---1LD_1RE0LG_1RF0RD_1LA1RD_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LA_---1RD_1LE0RG_1LF0LD_1RA1LD_1RA1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2253_01 : ~halts (TM_from_str "1RB0LA_0LC0RB_0RA1LD_0RE0LB_0LG1LF_1LE---_1LA1RG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2253_02 : ~halts (TM_from_str "1RB0LA_0LC0RB_0RA1LD_1LE0LG_0LF1LD_1LA1RF_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2253_04 : ~halts (TM_from_str "1RB0LA_0LC0RC_0LF1RD_1RE---_0RB0RG_0LA1LF_0LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2253_05 : ~halts (TM_from_str "1RB0LA_0LC0RC_0LF1RD_1RE---_0RB0RG_0LA1LF_0RC0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2253_06 : ~halts (TM_from_str "1RB0LA_0LC0RC_0LF1RD_1RE---_0RB0RG_0LA1LF_1LE0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2253_10 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RD1RC_1LE1RF_1LA0RG_---1RG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_0LD1LC_1RE1LF_1RA0LG_---1LG_1LC0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2253_11 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0RD_1LC0RF_0RA1RC_0RG1RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RA0LD_1RC0LF_0LA1LC_0LG1LE_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2253_12 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0RD_1LC0RF_0RA1RC_1RG1RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RA0LD_1RC0LF_0LA1LC_1LG1LE_---1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_13 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LG1LD_1LA0RB_1RD1RF_0RD---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RG1RD_1RA0LB_1LD1LF_0LD---_1LD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_14 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LG1LD_1LA0RB_1RD1RF_0RD1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RG1RD_1RA0LB_1LD1LF_0LD1LE_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_15 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RB_1RD1LF_0RF1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LB_1LD1RF_0LF1LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_16 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RB_1RD1RF_0LG---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LB_1LD1LF_0RG---_0LD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_17 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RB_1RD1RF_0RG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LB_1LD1LF_0LG---_0RA1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_18 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RB_1RD1RF_0RG---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LB_1LD1LF_0LG---_0RE0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_19 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RB_1RD1RF_0RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LB_1LD1LF_0LG---_1RA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_20 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RB_1RD1RF_1LF1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LB_1LD1LF_1RF1LG_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_21 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RB_1RD1RF_1RG---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LB_1LD1LF_1LG---_0RA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_22 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RB_1RG1RF_0RD---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LB_1LG1LF_0LD---_1RA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_23 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RB_1RG1RF_0RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LB_1LG1LF_0LG---_1RA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2253_24 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RC_1RG1RF_0RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LC_1LG1LF_0LG---_1RA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
