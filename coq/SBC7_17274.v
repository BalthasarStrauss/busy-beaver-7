(* SBC7_17274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1RE_1RB1LB_1LC1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0RE1RA_0LE0LF_1LC1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17274_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0RE1RA_1LF---_1LC1LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0RE1RA_1LF---_1LC1RF_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17274_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0RE1RA_1LF---_1LC1RF_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0RE1RA_1LF---_1LC1RF_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0RE1RA_1LF---_1LC1RF_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1LD1RE_1RB0LC_1LC1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_0LC---_1LC1LF_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17274_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_0LC---_1LC1LF_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_0LE0LC_1LC1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_0LF---_1LC1RF_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_0LF---_1LC1RF_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_0LF---_1LC1RF_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17274_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_0LF---_1LC1RF_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
