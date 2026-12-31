(* SBC7_15139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_00 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LD_1RE1RF_0LC0LF_1RB1LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_01 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LC0LE_1RF1RD_1RA0LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_02 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LC1RA_0RF1LE_0LD0LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LC1RA_0RF1LE_0RA0LD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LC1RA_0RF1LE_1LC0LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LC1RA_0RF1LE_1RB0LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LC1RF_0RF1LE_1RB0LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LC1RF_0RF1LE_1RB0LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_08 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LE1RA_1RG1RF_0RA1LC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1LF_1LE1RA_1LC0LE_0RE1LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_10 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1RD_0LE---_1RA0LF_1LE1RF_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1RD_0LE1RA_1RD0LF_1LE1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15139_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD1RG_0LE---_1RA0LF_1LE1RF_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15139_13 : ~halts (TM_from_str "1RB0RG_0RC0RB_0LD1RA_0RE0RF_1LD1LF_0LA0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15139_14 : ~halts (TM_from_str "1RB0RG_0RC0RB_0LD1RA_0RE1LD_1LF1RF_0LA0RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
