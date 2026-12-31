(* BEC7_2194.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2194) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2194_00 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0RA_1LE1RE_1RB0LE_0LB1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD0LA_1RE1LE_1LB0RE_0RB1LG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2194_01 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1LF_1LE1RA_1RB0LE_0RG0RE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1RF_1RE1LA_1LB0RE_0LG0LE_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2194_02 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_0LA0LG_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2194_04 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE1LC_1RB0LE_0RA---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE1RC_1LB0RE_0LA---_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2194_05 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE1RG_1RB0LE_0RA---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE1LG_1LB0RE_0LA---_1LA0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2194_06 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0RE0LG_1LD1LB_1RC0RF_1LC1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2194_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RB0LC_1LE1RF_0RD1LC_1RG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0LB0RC_1RE1LF_0LD1RC_1LG---_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2194_09 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RE1LD_1RB0LA_---1RA_1LG0RE_0LG0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2194_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_1LB0LD_1RB0RA_0LE---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE0RD_1RB0RD_1LB0LA_0RE---_0RC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2194_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1RE0LG_0RA0RE_1RA1RC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1LE0RG_0LA0LE_1LA1LC_1RD1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2194_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LC0LD_1LA1RE_1LC1RD_0RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RC0RD_1RA1LE_1RC1LD_0LG0LE_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2194_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LC0LD_1RA1RE_1LC1RG_0RE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RC0RD_1LA1LE_1RC1LG_0LE1LF_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2194_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LG_1LF---_0RD1RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RG_1RF---_0LD1LA_1RA0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2194_19 : ~halts (TM_from_str "1RB0RF_1LC1RF_---1LD_1LE0LD_0RA0LG_1RG1LA_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_---1RD_1RE0RD_0LA0RG_1LG1RA_1RC0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2194_20 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RD1LB_0LE0LD_0RF---_1RG0LC_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0LD1RB_0RE0RD_0LF---_1LG0RC_1LA0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=01 *)
