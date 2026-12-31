(* SBC7_12881.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12881) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RG_1RF---_0LD0LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA1RC_0RF0RG_1LE1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF---_0LD1RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF---_1LB1RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF---_1LB1RG_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF0RG_1RA0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12881_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0LE_0LE1RF_0RG---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12881_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0LE_0RF1RE_0RG0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0LA0RF_0RG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_12881_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0LB1RF_0RG---_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12881_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0LC0RF_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0LD0RF_0RG---_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12881_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0LG0LF_0RG---_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0LG0RF_0RG---_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12881_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RC0RF_0RG---_1LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
