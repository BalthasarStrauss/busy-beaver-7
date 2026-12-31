(* SBC7_17269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LC_0LE---_0LF1LE_1RG1RB_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LC_0LE0RF_0LF1LE_1RF1RB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_0LE---_1RA0LF_1LE1RF_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_0LE1RA_1RD0LF_1LE1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_0LE1RF_1RG1RF_1LC---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17269_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_0RE1LB_1LF1RC_0LC0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17269_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE0LB_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE0LD_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE0LE_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE0RB_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE1LE_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE1RA_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE1RA_1RD1RF_0RC1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17269_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE1RF_1RA1RC_1LC---_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17269_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1RE1LD_0LD1RF_1RB1LC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
