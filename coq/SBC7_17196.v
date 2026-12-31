(* SBC7_17196.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17196) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_17196_00 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RD1LE_0LB0LF_0RG---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_17196_01 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RD1LE_0LB1RC_0RG---_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_17196_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RD1LE_0LB1RC_0RG---_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_17196_03 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RD1LE_0LB1RC_0RG---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17196_04 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB0LF_0RG---_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17196_05 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB0LF_0RG---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17196_06 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1LF_0RG---_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17196_07 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1LF_0RG---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17196_08 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1RC_0RG---_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17196_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1RC_0RG---_1LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17196_10 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1RC_0RG---_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17196_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1RC_0RG---_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17196_12 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1RC_0RG---_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17196_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RC0LD_1LE0RG_1RB1RA_1RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17196_14 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RC0LD_1LE1LC_1RB1RA_1RE0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
