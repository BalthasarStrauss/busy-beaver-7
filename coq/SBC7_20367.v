(* SBC7_20367.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20367) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20367_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC0RB_1LF1LF_1LC0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC0RF_1LC1RD_0LG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC0RF_1LC1RE_0LG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RA_1LC0RF_0LC---_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RA_1LC0RF_0LC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RA_1LC1RF_1LC---_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RA_1LC1RF_1LC0LB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RA_1LC1RF_1LC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RA_1LF1RE_1RD0LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RF_1LC1LE_0LE1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RF_1LC1LE_1LE1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RF_1LC1RD_0LA---_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RF_1LC1RD_0LF1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RF_1LC1RD_1RB0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20367_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LE_1LC1RF_1LC1RE_1RB---_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
