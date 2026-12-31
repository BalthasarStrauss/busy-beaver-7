(* BEC7_2274.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2274) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2274_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RA1RE_1LA0RF_---0RG_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LA1LE_1RA0LF_---0LG_0LF1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RC_0LG1RF_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LC_0RG1LF_0LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2274_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RA1LB_1LG1LE_0LG0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [0] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_0LG1RF_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_0RG1LF_0LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2274_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_1RB0RG_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LB0LG_0RE1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF1RB_1LD1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF1LB_1RD1LF_0LC1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0LG_1RB0LD_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0RG_1LB0RD_0LC1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_1RB0LD_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_1LB0RD_0LC1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_1RB0LD_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_1LB0RD_1LB1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_1RB0LD_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_1LB0RD_1LE0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_1RB1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_1LB1LG_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF1RB_1LD1RF_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF1LB_1RD1LF_0LC1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2274_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RE0RD_0LF0LB_1RA1LG_1LE1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2274_15 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_0LF0RB_1RB1RD_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_0RF0LB_1LB1LD_1LF0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_16 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1RF0RC_1RB0LD_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1LF0LC_1LB0RD_1RB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1RF0RC_1RB0LD_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1LF0LC_1LB0RD_1RB1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1RF0RC_1RB0LD_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1LF0LC_1LB0RD_1RB1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1RF0RC_1RB0LD_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1LF0LC_1LB0RD_1RB1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2274_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LD_1LE0RG_1RF0RB_1LA1RE_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RD_1RE0LG_1LF0LB_1RA1LE_0LE1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2274_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RB1LA_1RB1RE_1LD1RF_1RD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LB1RA_1LB1LE_1RD1LF_1LD1LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2274_22 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RB1LA_1RB1RE_1RF1RG_0LE---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LB1RA_1LB1LE_1LF1LG_0RE---_1LD1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2274_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_0RB1RE_1RF0RG_1RB0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_0LB1LE_1LF0LG_1LB0RD_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2274_24 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RD1LA_1RB1RE_1LD1RF_1RD1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LD1RA_1LB1LE_1RD1LF_1LD1LG_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.
