(* BEC7_2187.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2187) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2187_00 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_1LE---_0LF0RC_1RA0LG_0LD0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_01 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RE1LD_1LC0LF_---1RA_0LD1RG_1LF0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2187_02 : ~halts (TM_from_str "1RB0RA_0LC0RB_1RF1LD_1LE0LG_1LC1LC_0LA1RB_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_03 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LG0LD_0LE1RC_1RF0LA_1RA0RC_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_04 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RD0LD_1RA0LE_1RF1LF_1RG1LG_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_05 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RA1LD_0RE1LF_---0LF_1LG1RC_1RE0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_06 : ~halts (TM_from_str "1RB0RA_0LC1LB_0RD1LD_0LE1LF_1RE0RA_1LB0LG_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_07 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RD0LD_1RE0LG_1LF0RA_---1LA_0RD1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2187_08 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1RD_1LC0LE_1RA1LF_1LG1RB_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_09 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RF0LD_1RA0LE_0RB1LC_1RG---_1LB0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_10 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG0LD_0LE0RA_0RF1LF_1RG1LA_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2187_11 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RF1RD_0LB1LG_1LD1LB_1RF0RA_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2187_12 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_1LB1LC_1RA0LG_---1LG_1RA1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2187_13 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_1LC0LG_0LF---_1RF1RA_0LD1RD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D A [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_14 : ~halts (TM_from_str "1RB0RA_0LC1LF_0RE1LD_1LE0LG_1RF1LD_---1RA_0LD1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2187_15 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD1LC_0LE0LF_1RE1RA_---1LB_1RC0RC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2187_16 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA0LD_1RC1LE_1LF0LB_0LD0RD_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_17 : ~halts (TM_from_str "1RB0RA_0LC1RB_0LD1LC_1RE1LF_1RA0LA_---1LG_0RG0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2187_18 : ~halts (TM_from_str "1RB0RA_0LC1RC_1RF1LD_1LE1LB_0LB1RC_1RG---_0RE0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0101 *)
Lemma bec7_2187_19 : ~halts (TM_from_str "1RB0RA_0LC1RE_0LE1LD_1LC0LG_1LF1LA_1RA1LC_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D A [1] [0] [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2187_20 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RC1RG_---1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2187_21 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RG1LD_1LE1RE_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2187_22 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD---_1LE1LB_0RF1RD_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RB_1RD---_1RE1RB_0LF1LD_0LG1LF_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2187_23 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1LG_1LE0RB_0RF0LB_1RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RB_1RD1RG_1RE0LB_0LF0RB_1LC1LF_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2187_24 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1LG_1LE0RE_0RF0LB_1RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RB_1RD1RG_1RE0LE_0LF0RB_1LC1LF_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
