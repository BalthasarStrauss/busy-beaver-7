(* SBC7_16592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_00 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RB_0RC0LE_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_01 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RE_0RC0LE_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16592_02 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RE_0RC0LE_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_03 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RE_0RC0LE_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_04 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RE_0RC0LE_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_05 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RE_0RC0LE_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_06 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RE_0RC0LE_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_07 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RG_0RC0LE_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_08 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RG_0RC0LE_0RD1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_09 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RG_0RC0LE_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16592_10 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RG_1RB0LF_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_11 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA1RE_---0LF_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16592_12 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA1RE_---0LF_0RG1LD_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16592_13 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA1RF_---1LD_0RG0LE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16592_14 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RG_0LA---_0LF0RB_0RD0LB_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
