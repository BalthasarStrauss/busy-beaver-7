(* SBC7_13253.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13253) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13253_00 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RB_0RE1RF_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13253_01 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RB_0RF---_0LD1RG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13253_02 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RE_0RF---_0LD1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13253_03 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RE_0RF---_0LD1RG_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13253_04 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RE_0RF---_0LD1RG_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13253_05 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RE_0RF---_1LB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13253_06 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RE_0RF---_1LB1RG_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13253_07 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RE_0RF---_1LE1RG_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13253_08 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RE_0RF---_1RA1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13253_09 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RE_0RF---_1RG0LE_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13253_10 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RE_0RF---_1RG1RG_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13253_11 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RG_0RE1RF_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13253_12 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RG_0RE1RF_0RD1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13253_13 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RG_0RE1RF_0RD1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13253_14 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1LE_0LA0RG_0RE1RF_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
