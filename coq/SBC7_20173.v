(* SBC7_20173.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20173) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_00 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE0RG_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_01 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE0RG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_02 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_03 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE1RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_04 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE0RG_0RF0RD_1RB0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20173_05 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE0RG_1RF0RD_1LF0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_06 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RF_0RC0RD_0RG0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_07 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RF_0RC0RD_0RG0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_08 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RF_0RC0RD_0RG0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_09 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RG_0RF0RD_1RB0LB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20173_10 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LD_0RE0LG_1RF---_1RG0LG_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20173_11 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LD_1LE0RE_0LB1RF_---1RG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20173_12 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LD_1RE0RG_1RF0LF_0LB0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_13 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RD0LB_0LC1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20173_14 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RD0LB_0LC1RE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
