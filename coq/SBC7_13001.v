(* SBC7_13001.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13001) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13001_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LA1RF_0RC1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LC0RD_0RG---_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LC0RD_0RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0LC0RD_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13001_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0LF_0RC1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13001_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_1LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_11 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_12 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13001_13 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_0RG---_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13001_14 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA0RF_0RA0RD_1LG---_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
