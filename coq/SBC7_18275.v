(* SBC7_18275.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18275) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18275_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RE_0RF1RG_1RA0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18275_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RF_0RF---_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18275_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RF_0RF0RB_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18275_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RG_0RF---_1RA0LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18275_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RG_0RF---_1RA0LG_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18275_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RG_0RF---_1RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18275_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RG_0RF---_1RA1LG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18275_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RG_0RF---_1RA1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18275_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RG_0RF---_1RA1RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18275_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0LE_0LA0RG_0RF---_1RA1RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18275_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0RE_0LA0RF_0LF0LC_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18275_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD0RE_0LA0RF_0LF1LF_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18275_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF0LE_0RG1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18275_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF0RG_---1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18275_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1LE_0LA0RE_0RF0RG_0LB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
