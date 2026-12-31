(* SBC7_16875.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16875) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_00 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RE1RG_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_01 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RG0RG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_02 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RG0RG_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_03 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RG0RG_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_04 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RG0RG_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_05 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RG0RG_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_06 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE---_0RC0RF_1RG0RG_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_07 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE0LA_0RC0RF_0LE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_08 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE0LA_0RC0RF_1RA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_09 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE0LA_0RC0RF_1RD0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_10 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE0RF_0RC0RD_0LF0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_11 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RE_0RC0RF_0LE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_12 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RE_0RC0RF_1RA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_13 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RE_0RC0RF_1RD0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16875_14 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RF_0RC0RD_0RG0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
