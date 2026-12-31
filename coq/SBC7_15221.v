(* SBC7_15221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15221_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_0LE1LD_1RF1RA_1RE1RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15221_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_0RE1LD_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15221_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_0RG1LE_0LF1LE_1RF1RA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15221_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RE1LD_0LA1RF_1RA1LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15221_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0LA_1RE1LD_---1RF_1RA0LG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15221_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0LA_1RE1LD_---1RF_1RA1LB_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_15221_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_0RF0LE_0RB1LC_1LC1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15221_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LF_1LD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15221_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_0LA---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15221_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_0LC---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15221_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_0LD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15221_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_0RB---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15221_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_0RE---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15221_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_0RG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15221_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_1LA---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
