(* SBC7_13228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13228_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RB_0RE0RF_0LC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13228_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RB_0RF0RD_0RG1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13228_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RC_0RA0RF_0RD0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13228_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0LG---_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13228_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0RG---_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13228_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0RG---_0LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13228_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0RG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13228_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0RG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13228_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA0RD_0RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13228_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LC0RD_0RG---_1LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13228_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LC0RD_0RG---_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13228_11 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LC0RD_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13228_12 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LC0RD_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13228_13 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LG0RD_0RC---_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13228_14 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0LG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
