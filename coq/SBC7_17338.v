(* SBC7_17338.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17338) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD0LE_1LE1RD_1RF0LD_---1RA_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17338_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1LA_0LF0RE_1LC0RB_1RA0LD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17338_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RE_0LF0RE_1LC0RB_1RA0LD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LD_0LD1LE_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LD_1RE0LF_0LC1RA_1LD1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17338_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LD_1RE1LD_0LC1RF_1RB1LC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_0LD1LE_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LE---_0LF1LE_1RF1RB_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17338_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LE---_0LF1LE_1RF1RB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
