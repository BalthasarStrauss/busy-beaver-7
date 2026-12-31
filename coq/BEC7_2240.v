(* BEC7_2240.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2240) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2240_02 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0RE0RF_0LC1RF_0RB1LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0LE0LF_0RC1LF_0LB1RG_1LD0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2240_03 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0RE0RF_1LG1RF_0RB1LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0LE0LF_1RG1LF_0LB1RG_1LD0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=001 *)
Lemma bec7_2240_04 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RE1LB_1RA0LF_1RG0RF_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LE1RB_1LA0RF_1LG0LF_0LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat E C [1] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2240_07 : ~halts (TM_from_str "1RB---_1LC1RE_1LE1LD_0RB0LF_1RG0LD_1LE0LA_1LD0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2240_08 : ~halts (TM_from_str "1RB---_1LC1RE_1RF0LD_1LE0LC_1LC0RF_1LA0RG_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LF0RD_1RE0RC_1RC0LF_1RA0LG_1LE1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2240_09 : ~halts (TM_from_str "1RB---_1LC1RE_1RF0LD_1LE0LD_1LC0RF_1LA0RG_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LF0RD_1RE0RD_1RC0LF_1RA0LG_1LE1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1000 *)
Lemma bec7_2240_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LC1LD_1LE0RG_1RE0RF_0RA0RD_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RC1RD_1RE0LG_1LE0LF_0LA0LD_1RC0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [0] [0] [0;0;0;0] [1;0;0;0] [0;0;0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2240_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LF1LD_1RE0LA_0RC0RE_1LB0LG_0LD1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2240_12 : ~halts (TM_from_str "1RB---_1LC1RF_0RD1LB_1RA0RE_1LF1LC_1LG1RD_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LD1RB_1LA0LE_1RF1RC_1RG1LD_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A G [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2240_13 : ~halts (TM_from_str "1RB---_1LC1RF_0RE1LD_0LB0LD_0RG0RA_1RB0RC_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LE1RD_0RB0RD_0LG0LA_1LB0LC_1RA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2240_14 : ~halts (TM_from_str "1RB---_1LC1RF_0RE1LD_0LB0LD_0RG0RA_1RB0RC_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LE1RD_0RB0RD_0LG0LA_1LB0LC_1RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2240_15 : ~halts (TM_from_str "1RB---_1LC1RF_1LC0LD_1LE0LD_0RB1RF_1RG1RE_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RC0RD_1RE0RD_0LB1LF_1LG1LE_0LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=001 *)
Lemma bec7_2240_16 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1LE0RC_0RB0RG_1RA0RE_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1RE0LC_0LB0LG_1LA0LE_1LF1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat F C [1] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2240_17 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE1LG_1RB0RE_0LD0RE_1LC0LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C E [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2240_18 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0RD_1LC0LE_1LD0LG_0RF0RA_1LA0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2240_19 : ~halts (TM_from_str "1RB---_1LC1RF_1RB1RD_1LE0LD_1LA0RE_0LG0RE_1LC1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2240_20 : ~halts (TM_from_str "1RB---_1LC1RF_1RB1RD_1LE0LD_1LA1LB_0LG0RF_0RE1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2240_21 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1RE0RB_0RF1RC_1LD1RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1LE0LB_0LF1LC_1RD1LF_0RG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G C [1] [0] [0;0] [0;1] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2240_22 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1RE0RB_0RF1RC_1LD1RF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1LE0LB_0LF1LC_1RD1LF_1LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G C [1] [0] [0;0] [0;1] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2240_24 : ~halts (TM_from_str "1RB---_1LC1RG_0RC0LD_0LE1LC_1RF1LE_1RA0RC_0RD1RB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E C [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
