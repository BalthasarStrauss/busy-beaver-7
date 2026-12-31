(* SBC7_19259.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19259) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19259_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RD1RE_0RF0RA_1LF0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19259_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RD1RE_1RF0RA_0LC0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19259_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RD1RE_1RF0RA_1LF0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19259_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE1LD_0LB1RA_1RF0LF_0RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_19259_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LF1LD_1RB0LB_0RF0LE_1RA0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19259_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE0LC_1RC0LF_1RB1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19259_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE0LC_1RC0LF_1RB1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19259_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE0LF_1RC0LF_1RB1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19259_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE0LF_1RC0LF_1RB1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19259_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE0LF_1RC0LF_1RF1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19259_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE1LB_1RC0LF_1RB1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19259_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE1LB_1RC0LF_1RB1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19259_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE1LB_1RC0LF_1RF1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19259_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE1LC_1RC1LF_0LC0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19259_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE1RD_1RC0LF_1RB1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.
