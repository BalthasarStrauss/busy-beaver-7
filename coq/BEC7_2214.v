(* BEC7_2214.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2214) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2214_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1RE0LD_1LA0RB_1LD1LF_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1LD---_1LE0RD_1RA0LB_1RD1RF_1RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2214_04 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RA1RD_1LE1LB_1RD0LF_0RC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LB_1LA1LD_1RE1RB_1LD0RF_0LC0RE_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2214_06 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD1RA_1LE0RA_---0LF_1RB0LF_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD1LA_1RE0LA_---0RF_1LB0RF_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2214_07 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD1RA_1LE0RA_0RF0LE_0LA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD1LA_1RE0LA_0LF0RE_0RA---_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2214_08 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB0LB_0RF1RE_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB0RB_0LF1LE_1RC0LA_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2214_09 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_---0LF_1RB0LF_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_---0RF_1LB0RF_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2214_10 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RF_---0LF_1RB0LF_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LF_---0RF_1LB0RF_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2214_11 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA1LF_0LE1LB_1LC---_1LG0RA_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G G [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2214_12 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RF_1LE0RB_0LD0LA_---1RA_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1LF_1RE0LB_0RD0RA_---1LA_0RE0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2214_14 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1LF_1RE0LD_1LC1RD_0RB1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1RF_1LE0RD_1RC1LD_0LB1LD_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2214_15 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RA_1RE0LD_1LF1RF_0LB1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LA_1LE0RD_1RF1LF_0RB1RB_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2214_17 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RC_0LE0RG_0LE1LA_1RG---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LC_0RE0LG_0RE1RA_1LG---_1LA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2214_18 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RC_0LE0RG_0LE1LA_1RG---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LC_0RE0LG_0RE1RA_1LG---_1LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2214_22 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1LA_1LC1RE_1RD0RF_---0RG_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD1RA_1RC1LE_1LD0LF_---0LG_1LC0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2214_23 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE1LA_0LF1LC_0LF0RE_1LG---_1RA0LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2214_24 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RE0LD_1LB0LC_0RA0RF_---1RE_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LE0RD_1RB0RC_0LA0LF_---1LE_0RD1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.
