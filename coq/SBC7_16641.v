(* SBC7_16641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16641_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC1RG_1LF0LE_0RA0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC1LG_1RF0RE_0LA0LD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RA0LD_0LE1RB_1RC0LB_1RG0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RA0LD_0LE1RB_1RC0LB_1RG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RA0LD_0LE1RB_1RC0LB_1RG0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RA0LD_0LE1RB_1RC0LB_1RG0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC1RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LC1RF_1RA0RA_1LC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LC1RF_1RA0RA_1LC1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16641_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LC1RF_1RA0RA_1LC1RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=101000 d1a=101 *)
Lemma sbc7_16641_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF1LD_0LE---_0LF0LB_0RG0RA_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;1;0;0;0] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=101000 d1a=101 *)
Lemma sbc7_16641_12 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF1LD_0LE---_0LF0LB_0RG0RA_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;1;0;0;0] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=101000 d1a=101 *)
Lemma sbc7_16641_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF1LD_0LE---_0LF0LB_1RG0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;1;0;0;0] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=101000 d1a=101 *)
Lemma sbc7_16641_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF1LD_0LE---_1LF0LB_1RG0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;1;0;0;0] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.
