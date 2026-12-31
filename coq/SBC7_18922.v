(* SBC7_18922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18922_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE0LG_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18922_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE0LG_1RF0LG_0RA---_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18922_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE0LG_1RF0LG_0RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18922_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1LB_1RC0LF_1RB1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18922_04 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1LB_1RC0LF_1RF1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18922_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1LB_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18922_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1LB_1RF0LG_0RA---_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18922_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1LB_1RF0LG_0RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_18922_08 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1LC_1RF1LG_0LG---_0LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18922_09 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1LG_1RC0LF_1RB1LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18922_10 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1LG_1RC0LF_1RF1LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18922_11 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1RD_1RC0LF_1RF1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18922_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1RD_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18922_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1RD_1RF0LG_0RA---_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18922_14 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1RD_1RF0LG_0RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.
