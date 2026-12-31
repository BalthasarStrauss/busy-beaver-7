(* SBC7_18255.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18255) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18255_00 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RB_0LF---_1LG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18255_01 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RB_0LF---_1LG0LB_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18255_02 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0LG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18255_03 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0LG---_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18255_04 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18255_05 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18255_06 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18255_07 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_1LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18255_08 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18255_09 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18255_10 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18255_11 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18255_12 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18255_13 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_0RG---_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18255_14 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RE_0LC0RF_1LG---_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
