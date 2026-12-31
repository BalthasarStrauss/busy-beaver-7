(* BEC7_2250.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2250) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2250_02 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LF_1RE0RA_1LF0RE_0RB0LC_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RF_1LE0LA_1RF0LE_0LB0RC_0RC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2250_03 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LF_1RE0RA_1LF0RG_0RB0LC_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RF_1LE0LA_1RF0LG_0LB0RC_0RD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2250_04 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LF_1RE1RA_1LF0RE_0RB0LC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RF_1LE1LA_1RF0LE_0LB0RC_0RC1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01000 *)
Lemma bec7_2250_06 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RC_0RG0LE_0RA0LF_0LG1LE_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LC_0LG0RE_0LA0RF_0RG1RE_0RC1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B F [1] [0] [0;1;0;1;0] [0;1;0;0;0] [1;1;0;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2250_07 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LB_0LE0RE_1LF0RF_0RG0LF_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RB_0RE0LE_1RF0LF_0LG0RF_1RD0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C F [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2250_08 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RB_0LE0RE_1LF0RF_0RG0LF_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD1LB_0RE0LE_1RF0LF_0LG0RF_1RD0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C F [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2250_14 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RG_1LF0RE_0RC0LE_0RB0LE_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_1RD1LG_1RF0LE_0LC0RE_0LB0RE_1LA0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B E [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=00100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2250_17 : ~halts (TM_from_str "1RB---_1RC1RD_0LB0RD_1RE0RF_1LF0RC_0LA0LG_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_0RB0LD_1LE0LF_1RF0LC_0RA0RG_1RE0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2250_18 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LC_1LG0RE_1LA0RF_0RE1RA_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RC_1RG0LE_1RA0LF_0LE1LA_0LE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2250_19 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RE_0RF0LE_0LG0LD_1RA0RD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LE_0LF0RE_0RG0RD_1LA0LD_1LB1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2250_20 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RB_0RF0LE_0LG0LD_1RA0RD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LB_0LF0RE_0RG0RD_1LA0LD_1LB1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2250_23 : ~halts (TM_from_str "1RB---_1RC1RE_0LC0LD_1LE0RD_1LF1RA_0LG1RD_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_0RC0RD_1RE0LD_1RF1LA_0RG1LD_0LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A G [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2250_24 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LG_1LA0RD_0LF0RD_0LC1LF_1LD0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
