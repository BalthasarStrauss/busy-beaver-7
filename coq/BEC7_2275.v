(* BEC7_2275.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2275) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2275_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_1RB1RE_1RF0LD_1RD1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_1LB1LE_1LF0RD_1LD1LG_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2275_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_1RB1RE_1RF1RF_1RD1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_1LB1LE_1LF1LF_1LD1LG_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2275_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RB0LD_---1RF_1RG0RC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LB0RD_---1LF_1LG0LC_1LB0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2275_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_0RB1RE_1RF0RC_1RB0LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_0LB1LE_1LF0LC_1LB0RD_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2275_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_1RB1RE_1LD1RF_1RD1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_1LB1LE_1RD1LF_1LD1LC_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2275_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_1RB1RE_1RF0LD_1RD1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_1LB1LE_1LF0RD_1LD1LC_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2275_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_1RB1RE_1RF1RF_1RD1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_1LB1LE_1LF1LF_1LD1LC_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2275_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LA_0RB1RE_1RF0RG_1RB0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RA_0LB1LE_1LF0LG_1LB0RD_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2275_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LA_0RB1RE_1RF1RG_1RB0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RA_0LB1LE_1LF1LG_1LB0RD_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2275_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LE1LA_1RC0RD_0RC0LF_1LG---_0LG0LC") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A D [1] [0] [0;0] [1;0] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2275_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LE1LA_1RC0RD_1RD0LF_1LG---_0LG0LC") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A D [1] [0] [0;0] [1;0] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2275_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LB_1RG0RE_1RC0LF_0LD---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LD1RB_1LG0LE_1LC0RF_0RD---_1RA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2275_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE1LA_1LF0RB_---1RA_0LF0LG_0LE1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2275_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE1LA_1RF0RE_1LA0RG_1RC---_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LE1RA_1LF0LE_1RA0LG_1LC---_0RF1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2275_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE1LA_1RG0RB_1LC0RF_0LF1LA_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2275_22 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_1RC0RE_1LA0RG_1RE---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF1RA_1LC0LE_1RA0LG_1LE---_0RC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2275_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_0RB1RE_1RF0RC_1RB0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_0LB1LE_1LF0LC_1LB0RD_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2275_24 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_1RF0RE_1LA0RG_0RG---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_1LF0LE_1RA0LG_0LG---_1RC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
