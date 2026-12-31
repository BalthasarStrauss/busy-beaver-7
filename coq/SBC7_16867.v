(* SBC7_16867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE0RG_0RC0RD_0LA---_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_0RC0RD_0LA---_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_0RC0RD_0LA---_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_0RC0RD_0LA---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_0RC0RD_0LA---_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_0RC0RD_0LA---_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_0RC0RD_0LG---_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_07 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_1LC0RD_0LA---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_08 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_1LC0RD_0LD---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16867_09 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16867_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RG1LD_0RE1RF_---0LF_0RG0LA_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_16867_11 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE0LD_0RC---_0LF0LG_1LG1LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RE0RD_0LC---_0RF0RG_1RG1RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G E [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16867_12 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE0LD_1LB0LG_1RF0LA_0RB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RE0RD_1RB0RG_1LF0RA_0LB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16867_13 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LF0LD_0LE---_1LC0LD_1RF0RB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16867_14 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LF0LD_0RE0LD_0LB---_1RF0RB_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
