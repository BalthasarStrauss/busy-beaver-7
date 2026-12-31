(* SBC7_16874.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16874) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_00 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1LA1RE_0RC0RF_1RD0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_01 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1LE1RF_---1RD_0RC0RG_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_02 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1LE1RF_---1RD_0RC0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_03 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1LE1RF_---1RD_0RC0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_04 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_0LG1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_05 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE0RG_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_06 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_07 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE0RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_08 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE0RG_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_09 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE0RG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_10 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE1RG_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_11 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE1RG_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_12 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_13 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE1RG_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16874_14 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE1RG_1LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
