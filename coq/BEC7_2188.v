(* BEC7_2188.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2188) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2188_02 : ~halts (TM_from_str "1RB0RA_0RC1LC_0LD1LG_1LE---_1LA0LF_0LE0LB_1RA1RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2188_03 : ~halts (TM_from_str "1RB0RA_0RC1RA_1RD0LA_1LE1RE_1LC0LF_1LG---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_1LD0RA_1RE1LE_1RC0RF_1RG---_0RB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2188_04 : ~halts (TM_from_str "1RB0RA_0RC1RA_1RD0LA_1LE1RG_1LF0LE_0LB0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_1LD0RA_1RE1LG_1RF0RE_0RB0RF_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B F [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2188_05 : ~halts (TM_from_str "1RB0RA_0RC1RD_0LD1RG_0RE1RD_1LE0LF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_0RD1LG_0LE1LD_1RE0RF_1LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2188_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG0LD_0LE1LC_0LF0LG_1RA---_1LE0RC") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_2188_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG1LD_1RE---_1LG0LF_0LC1LE_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2188_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1LE1RG_1LF1LE_1RD0LD_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2188_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA1LC_0LF0RD_1LG---_0LD1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2188_12 : ~halts (TM_from_str "1RB0RA_1LC1LD_0LF1LD_0LE1LG_0LC---_1RA1LB_0RG1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2188_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0RD_1LA1LE_1LC0LE_0LD1LG_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2188_18 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RD1RB_1LE0LB_1LG0LF_---0LD_1RA1LE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2188_19 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RD1LB_0RE1RD_1RA0LA_0RG0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LD1RB_0LE1LD_1LA0RA_0LG0RC_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B B [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2188_20 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_0LE0LG_1RE0RF_1RA---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_0RE0RG_1LE0LF_1LA---_1LB1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=01 *)
Lemma bec7_2188_22 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RD0LD_1LC1LE_---0LF_1RA1LG_1LF0RC") c0.
Proof. solve_becpos7_vm 5000%N 7%nat G A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2188_23 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LE_1RA1LC_1LB0RC_1LG0LC_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2188_24 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1RA_1LE1LD_0LF1LB_1RB0LB_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.
