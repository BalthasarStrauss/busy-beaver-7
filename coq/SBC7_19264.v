(* SBC7_19264.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19264) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19264_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_1LE1LC_1RE1RF_0RA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19264_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19264_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19264_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19264_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA1LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19264_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19264_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA1LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19264_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LF_1RE1RC_0RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19264_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LF_1RE1RC_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19264_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB1LD_0RD0LE_0LF0RB_1RG0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19264_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RC1LD_0RD0LE_0LF0LC_1RG0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19264_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RC1LD_0RD0LE_0LF1LB_1RG0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19264_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RC1LD_0RD0LE_0LF1RE_1RG0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19264_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LB_1RF1RE_1RD0RA_1LC0RC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19264_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LD_0RF0RF_1LE1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
