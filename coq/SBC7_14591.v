(* SBC7_14591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_00 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_0LE1LA_0LB1LE_1RG0RA_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_01 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_02 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_03 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_04 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_05 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_06 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_07 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_08 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_09 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_10 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_11 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_0RG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_12 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_13 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_1RG0RA_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14591_14 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LA_0LB1LE_1RG0RA_0LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
