(* SBC7_20368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RF_1LC1RE_1RB---_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RF_1LC1RE_1RB0LB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LE1RA_1LC1RF_1LC0LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LE1RA_1LC1RF_1LC1LC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1RE1RF_1LC1RE_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE0RD_1RA1RF_1LC1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20368_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1LD_1RE1RF_1LC0RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20368_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1LD_1RE1RF_1LC0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1LD_1RG1RF_1LC---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1RA_---1RF_1LC1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1RA_0LC1RF_1LC0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1RA_1LC0LE_0RD1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1RA_1LC0LF_0RD1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1RA_1LC1LB_0RD1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20368_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1RA_1LC1RE_1LC1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
