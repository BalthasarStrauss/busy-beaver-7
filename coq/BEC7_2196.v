(* BEC7_2196.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2196) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2196_00 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RD_1LE1LE_1RB0LE_1RA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LD_1RE1RE_1LB0RE_1LA1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2196_01 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_0RE0LD_0LA1LC_1LB1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_0LE0RD_0RA1RC_1RB1LA_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2196_02 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RD_1LE0LB_1RB0LE_1RA0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LD_1RE0RB_1LB0RE_1LA0RD_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2196_03 : ~halts (TM_from_str "1RB0RG_1LC---_0LC0LD_1LE1RG_1RF0RA_1LG1RE_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RC0RD_1RE1LG_1LF0LA_1RG1LE_1RC1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2196_04 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RE0LD_1LC0LC_1LD1RF_1RA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_0LE0RD_1RC0RC_1RD1LF_1LA0LD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2196_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD1LB_1RA1LE_1LD0LF_0LE---_1LE0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2196_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE0RA_1RD1RB_1LD1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD0RC_1LE0LA_1LD1LB_1RD1LF_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2196_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE0LC_1LF1LC_0RB---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RG0RD_1RE0RC_1RF1RC_0LB---_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2196_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LF0LD_1LE0LC_1RF1LC_1RB0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RF0RD_1RE0RC_1LF1RC_1LB0LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2196_15 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RA_1LF1RE_0RF1RE_0RG0LF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LA_1RF1LE_0LF1LE_0LG0RF_1RC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2196_16 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD0LA_1LE1RF_1LB0RB_---1RG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD0RA_1RE1LF_1RB0LB_---1LG_0RA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2196_17 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LC1LD_0RE0LB_0RF1RE_0LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_1RC1RD_0LE0RB_0LF1LE_0RB0LA_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2196_18 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RA_0RE1LE_0RF0LB_0RC1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LA_0LE1RE_0LF0RB_0LC1LF_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2196_19 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0LE_1RA1LC_0RF0LB_1RE---_1RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2196_20 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LD0RA_0RG0LE_1LB1LF_0LB---_1LE0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2196_22 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RA_0RG0LE_1LB1LF_0LB---_1LE0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2196_23 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RE_1RE0RA_1LB1RB_0RG1LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0LE_1LE0LA_1RB1LB_0LG1RE_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
