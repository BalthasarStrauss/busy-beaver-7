(* SBC7_18230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18230_00 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RE_1LC0RB_0RD1LF_0LG0RA_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18230_01 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RE_1LC0RB_0RD1LF_0LG1RA_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_18230_02 : ~halts (TM_from_str "1RB0LA_0LB0RC_1RD---_1LE1RA_0RA0LF_0LG0RE_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18230_03 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0LA_1LC0RE_1RF0LD_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18230_04 : ~halts (TM_from_str "1RB0LA_0LC---_0RE0RD_1RC0RA_1RF0LG_1LE1RD_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18230_05 : ~halts (TM_from_str "1RB0LA_0LC---_0RE0RD_1RC0RA_1RF0LG_1LE1RD_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18230_06 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1LC_1RA1RE_0RD0RF_1LF0LG_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1;1;1] [0] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18230_07 : ~halts (TM_from_str "1RB0LA_0LC---_1RE0LD_1LC1RB_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_18230_08 : ~halts (TM_from_str "1RB0LA_0LC0LA_1RD1LB_0RE---_1LB0RF_1RG0LA_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_18230_09 : ~halts (TM_from_str "1RB0LA_0LC0LA_1RD1LB_0RE---_1LB0RF_1RG0LE_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18230_10 : ~halts (TM_from_str "1RB0LA_0LC0RB_0RD1LA_1RE0LG_1LA0RF_1RD0LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18230_11 : ~halts (TM_from_str "1RB0LA_0LC0RB_0RD1LA_1RE0LG_1LA0RF_1RD0LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18230_12 : ~halts (TM_from_str "1RB0LA_0LC0RB_0RD1LA_1RE0LG_1LF0RF_1RD0LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18230_13 : ~halts (TM_from_str "1RB0LA_0LC0RB_0RD1LA_1RE1LB_1LA0RF_1RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18230_14 : ~halts (TM_from_str "1RB0LA_0LC0RD_---1LA_1RE0LA_1RF0RG_1LG0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
