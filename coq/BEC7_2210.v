(* BEC7_2210.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2210) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2210_00 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RG0LD_1RE0LC_0LF0RA_1RA1LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_0LG0RD_1LE0RC_0RF0LA_1LA1RB_---1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2210_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RC_0LE1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LC_0RE1LG_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2210_02 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0RE0LC_1RA0RC_0LA---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LF0RD_0LE0RC_1LA0LC_0RA---_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2210_03 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RB0LD_0RE0LC_1RA0RF_---0LD_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1LB0RD_0LE0RC_1LA0LF_---0RD_0RE0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2210_06 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RC_1LE1RF_0RA1LD_1RG0LE_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0RA0LC_1RE1LF_0LA1RD_1LG0RE_1LE1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2210_07 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RC_0LE1RA_0LA1LF_1LD1LG_0LA1RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2210_08 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LA1RG_1LE0RD_1LB1LF_0RD1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RB_0RA1LG_1RE0LD_1RB1RF_0LD1RC_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A B [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2210_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LC1LA_1RA0RE_1LF1RE_0LC0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0RC1RA_1LA0LE_1RF1LE_0RC0LD_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2210_13 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1LF1LF_0LG0LF_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2210_14 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA0RC_1LB0LF_1LG0RF_0RC0LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2210_15 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0RC_0RB1LE_0LA0LC_1LB0LG_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=0101 *)
Lemma bec7_2210_16 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LA0LD_1LE0RA_1LC1LF_0LG0RG_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D B [0] [1] [1;1;0;1] [0;1;0;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2210_18 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LA0RC_1LE1RF_0RA1LD_0RF0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_0RA0LC_1RE1LF_0LA1RD_0LF0RE_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2210_19 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LC1LA_1RA0RE_1LF1RE_0LC0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_0RC1RA_1LA0LE_1RF1LE_0RC0LD_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2210_20 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1LC0LG_1RD0RF_1RA0RE_1LC0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2210_21 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LF1LD_1RA0RC_0RB1LG_0LD1LE_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2210_23 : ~halts (TM_from_str "1RB1RE_0LC1RC_0LD1LA_---1RA_1LB0RF_1LG1RF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LC_0RD1RA_---1LA_1RB0LF_1RG1LF_0RG0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat F G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
