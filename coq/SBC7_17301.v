(* SBC7_17301.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17301) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17301_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0LE1LD_1RE1RF_---0RB_1LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17301_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0LE1LD_1RE1RF_---1LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17301_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0LE1LD_1RF---_1RA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17301_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0LE1LD_1RF---_1RA0RA_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17301_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0LE1LD_1RF---_1RF1RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17301_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0LE1LD_1RF0LB_1RA---_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17301_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_1RA1LE_0LF1LE_1RD---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17301_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_1RE0LD_1RF1LA_0RE1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17301_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_1RE1LD_1RC1RF_0LB0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17301_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LC0RF_1RD1RA_0LE---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17301_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LC1RB_0LC1RF_1RB---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17301_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LC1RB_0LD1RF_1RB---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17301_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LC1RB_0LG1RF_1RB---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17301_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LC1RB_0RA1RF_1RB---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17301_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LC1RB_0RF1RF_1RB---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
