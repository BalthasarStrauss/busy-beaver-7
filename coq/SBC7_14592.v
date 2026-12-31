(* SBC7_14592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_00 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_1LE1LG_0LB1LE_0RG0RA_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_01 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0LG_0LE1LD_1RE1RF_0LA0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14592_02 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1LA_0RB0LE_0LG0LC_0RG---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_03 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_04 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_05 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_06 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_07 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_08 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_09 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_10 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_11 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_12 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_13 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14592_14 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
