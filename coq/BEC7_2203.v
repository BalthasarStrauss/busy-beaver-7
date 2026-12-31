(* BEC7_2203.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2203) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2203_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_0LE1LA_0LF0LD_1RA---_0LF0RE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E G [1] [0] [1;1;0] [1;1;1] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2203_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD---_1LA1RE_1RF1RG_0RD1LF_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD---_1RA1LE_1LF1LG_0LD1RF_0LF0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2203_07 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RB_1LE1RC_1LF0LE_0RF1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LB_1RE1LC_1RF0RE_0LF1LA_1RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2203_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD1LB_0LE0RA_1LA0LG_1LE1RC_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E C [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2203_10 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0RC_1LA1RC_1LF0LG_0LG---_1LD0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2203_11 : ~halts (TM_from_str "1RB1LE_1LC1LF_---1LD_1LE0LD_0RB1RG_1LG0RE_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---1RD_1RE0RD_0LB1LG_1RG0LE_0LF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2203_12 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LE0RD_---0RB_1LF0LC_1LA1LA_0LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E G [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2203_13 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD1LB_1RA0RF_---1RD_0RA1RD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD1RB_1LA0LF_---1LD_0LA1LD_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=001 *)
Lemma bec7_2203_15 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LB_0LA0LF_1LG0LD_1LE1RA_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 7%nat E B [1] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2203_16 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RB_0LA1LG_1LF1RF_1LD0LA_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2203_17 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_0LA---_1LA0LF_0LD1RE_0LE0RF") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2203_18 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RE_1LA0LD_0LF0LG_1RA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LE_1RA0RD_0RF0RG_1LA0LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2203_19 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD---_1LA0LD_1LD0RF_1LD1RB_1RE1RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [1] [1;0;1] [0;0;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2203_20 : ~halts (TM_from_str "1RB1LE_1RC1LF_0LD0RC_0RA1LD_1LA---_1LB1RG_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2203_21 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RA_1LG0LE_0RC0LF_1RD---_1LB0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2203_22 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RC_1RA1LA_0LC0LF_1LG---_1LB0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2203_23 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0RC_0LE0RC_0LA1LF_1LA---_1RB0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2203_24 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0RG_0LE0RC_1LA0LB_0RB1RF_---0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E F [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.
