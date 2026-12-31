(* SBC7_13311.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13311) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_00 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1LG0RG_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_01 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1LG0RG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_02 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1LG0RG_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_03 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1LG1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_04 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_05 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_06 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE1RG_0LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_07 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_08 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RE1RG_1RF0RD_0RB1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_09 : ~halts (TM_from_str "1RB0LB_1LC---_0LE0LD_0RB1RB_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_10 : ~halts (TM_from_str "1RB0LB_1LC---_0LE0RD_---1LB_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_11 : ~halts (TM_from_str "1RB0LB_1LC---_0LE0RD_0RE1LB_1RE1RF_0RA0RG_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_12 : ~halts (TM_from_str "1RB0LB_1LC---_0LE0RD_1LC1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_13 : ~halts (TM_from_str "1RB0LB_1LC---_0LE0RD_1RC1LB_1RE1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13311_14 : ~halts (TM_from_str "1RB0LB_1LC---_0LE0RD_1RE1LB_1RD1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
