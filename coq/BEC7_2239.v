(* BEC7_2239.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2239) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2239_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0RD_1LF1RE_1RD0LB_0RB0LG_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0LD_1RF1LE_1LD0RB_0LB0RG_1RA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2239_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0RD_1LF1RE_1RD1LC_0RB0LG_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0LD_1RF1LE_1LD1RC_0LB0RG_1RA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2239_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1RD_1RA0RE_1LC1RG_0RB0LF_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF1LD_1LA0LE_1RC1LG_0LB0RF_1LD1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2239_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1RD_1RG0RE_0LF0RC_0RB0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF1LD_1LG0LE_0RF0LC_0LB0RF_1LA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2239_06 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1RD_1RG0RE_1LC0RC_0RB0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF1LD_1LG0LE_1RC0LC_0LB0RF_1LA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2239_08 : ~halts (TM_from_str "1RB---_1LC1RC_0LD0LC_0RE1LE_1RF1RG_0RE0RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0RD0RC_0LE1RE_1LF1LG_0LE0LG_1RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2239_09 : ~halts (TM_from_str "1RB---_1LC1RC_1LF0RD_1LA0RE_1RC1RF_1RD0LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_1RF0LD_1RA0LE_1LC1LF_1LD0RG_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2239_10 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_0RC1LB_1RA1RF_1RG0RF_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_1LE0RD_0LC1RB_1LA1LF_1LG0LF_1LD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2239_18 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RB_0RB1RF_1RD0LE_1LD1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LB_0LB1LF_1LD0RE_1RD1LG_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2239_19 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RB_0RB1RF_1RD0LE_1RG0LD_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LB_0LB1LF_1LD0RE_1LG0RD_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2239_22 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1LC0LG_1RF0RA_1RB0RF_1RC1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2239_23 : ~halts (TM_from_str "1RB---_1LC1RE_0LG1RD_0RB0RE_0RF0LA_1LB1RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RG1LD_0LB0LE_0LF0RA_1RB1LB_1RD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2239_24 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_1LA1LG_1LF0RG_1RA0LF_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LE0RD_1RA1RG_1RF0LG_1LA0RF_1LE0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat E F [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.
