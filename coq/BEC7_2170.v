(* BEC7_2170.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2170) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2170_01 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RF_1RF0LE_1LC0LD_1LA0RG_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LF_1LF0RE_1RC0RD_1RA0LG_1LC1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2170_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1RD_0RC1RG_1LF0RA_1RD0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RE1LD_0LC1LG_1RF0LA_1LD0RF_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2170_05 : ~halts (TM_from_str "1RB---_0LC0RB_0RF0LD_1RE0LF_1LF1LE_1RG1LD_1RA0LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2170_06 : ~halts (TM_from_str "1RB---_0LC0RB_0RG0LD_1RE1LG_0LF1LD_1RA1LE_1LE0LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2170_11 : ~halts (TM_from_str "1RB---_0LC0RF_1LG1LD_0LE1RE_1RA1LC_1RD0RF_0LD1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2170_12 : ~halts (TM_from_str "1RB---_0LC0RF_1RB0LD_1LE0RB_1LC1RG_1RE1RA_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LB0RD_1RE0LB_1RC1LG_1LE1LA_1LE1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)
Lemma bec7_2170_13 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_1LE1RB_1LC0RB_0RE1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LF0RD_1RE1LB_1RC0LB_0LE1LG_1LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2170_14 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1LD_1LE1LF_0LB---_0LC1LD_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2170_15 : ~halts (TM_from_str "1RB---_0LC1LB_1RF0LD_0LE0RG_0RC1LF_1RD1LA_1RB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=1111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2170_17 : ~halts (TM_from_str "1RB---_0LC1LF_1RF1LD_1LE1RE_1LB0LC_1RG0RC_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2170_18 : ~halts (TM_from_str "1RB---_0LC1LF_1RF1LD_1LE1RE_1LB0LC_1RG1LE_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2170_19 : ~halts (TM_from_str "1RB---_0LC1RD_1LD1LC_1RE1RD_1RA0LF_1RG1LF_0RG0LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat F G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2170_20 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0RC_0RB0LD_1RF0RD_0RG1RA_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1RD0LC_0LB0RD_1LF0LD_0LG1LA_1LC1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat F D [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2170_21 : ~halts (TM_from_str "1RB---_0LC1RE_1RD0LB_1LE0RG_0LG0LF_1LA1LB_1LC0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2170_24 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_1LE1RB_0RF0LB_0LD1RF_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_1RE1LB_0LF0RB_0RD1LF_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
