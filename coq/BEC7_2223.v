(* BEC7_2223.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2223) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_00 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0LE1LD_0RF0LC_1LA0RF_0LD0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2223_02 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0LE_1LE0RG_1LF1LB_1RD0LC_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_03 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_1LE---_0RF0LB_0RC1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_1RE---_0LF0RB_0LC1LF_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_04 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_1LE1LB_0RF1RD_0RC1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_1RE1RB_0LF1LD_0LC1LF_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_05 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_1LE1RF_0RD0LB_0RC1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_1RE1LF_0LD0RB_0LC1LF_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_06 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_1LE1RF_0RF0LB_0RC1RD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_1RE1LF_0LF0RB_0LC1LD_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_07 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RC_1LB1RE_0RF0LD_0LB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LC_1RB1LE_0LF0RD_0RB0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_08 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RC_1LB1RE_0RF0LD_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LC_1RB1LE_0LF0RD_1RD0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_09 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RD_1LB1RE_0RF1LC_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LD_1RB1LE_0LF1RC_1RD0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_10 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB0LB_0RF1RE_1LC0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB0RB_0LF1LE_1RC0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_11 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RC_0RF1LD_0LB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LC_0LF1RD_0RB0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2223_12 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_1LB1RC_0RF1LD_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LE_1RB1LC_0LF1RD_1RD0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2223_14 : ~halts (TM_from_str "1RB---_0RC0LC_1LC1LD_0LE0LF_1RF0LD_0RG0RA_0RF0RC") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2223_15 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_0RE1LF_1RC0LF_1RD0LF_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_0LE1RF_1LC0RF_1LD0RF_0LG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2223_16 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_1LE0RA_1RB0LE_1RB1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LF_1RE0LA_1LB0RE_1LB1LG_0RG0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2223_17 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_1LE0RA_1RB0LE_1RB1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LF_1RE0LA_1LB0RE_1LB1LG_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=010 *)
Lemma bec7_2223_18 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LA_1LE0RG_1LG1LF_0RG1LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1LD0RA_1RE0LG_1RG1RF_0LG1RB_0LC0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C E [0] [1] [0;1;1] [0;1;0] [0;1;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2223_19 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_1LE0RD_0LB1LF_1LG0LA_1LC1RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2223_22 : ~halts (TM_from_str "1RB---_0RC0LD_1LA0RE_1LG0LC_0RF1RE_1LD1RF_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RA0LE_1RG0RC_0LF1LE_1RD1LF_1RB1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2223_23 : ~halts (TM_from_str "1RB---_0RC0LD_1LA0RE_1LG0LC_0RF1RE_1LD1RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RA0LE_1RG0RC_0LF1LE_1RD1LF_1RB1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2223_24 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LC_1LE1RF_1RB0LE_1RB0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RC_1RE1LF_1LB0RE_1LB0LG_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
