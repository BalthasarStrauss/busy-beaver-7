(* SBC7_18330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_18330_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB1RF_1LF---_1RB0LA_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18330_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RB0RD_0RB1LE_0LF---_1LA0LB_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18330_02 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA0LB_---1RE_0RE0RF_0RA0RG_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18330_03 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA1RD_0RG0LE_1RF1LA_0RC---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18330_04 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE1LA_0RF1RC_1LD0RD_---1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18330_05 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE1LA_1RF1RC_1RG0RD_---0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18330_06 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RD1LC_1RG0RE_0RF1LA_---1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18330_07 : ~halts (TM_from_str "1RB0LB_1LC1RB_0RD0LB_---0LE_1RE0RF_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18330_08 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_---1RE_1LD1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18330_09 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_---1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18330_10 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_---1RE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18330_11 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_0LF1RE_1RF0RG_0RA0RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18330_12 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_0RE1RE_1RF0RG_0RA0RE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18330_13 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_1LA1RE_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18330_14 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RD0LB_1LA1RE_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
