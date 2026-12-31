(* SBC7_12997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12997_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0LC0RF_0RG---_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12997_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RF0RE_0LB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12997_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RF1RF_0LD1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F A [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12997_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0LD---_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_12997_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1LC1RF_0RG---_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12997_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1RF0RF_1LE0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12997_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1RE_0LG0RF_0LE---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12997_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1RE_0RB0LF_0RG0RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12997_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1RE_0RB0RF_0LG---_0LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12997_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1RE_1LB0LF_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12997_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RD_0RG0RB_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12997_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RD_1RG0RB_1LG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12997_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_0RD0LC_0RG---_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12997_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_1RB1RD_---0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12997_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_1RB1RD_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
