(* SBC7_17300.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17300) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17300_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0LE0RF_1RF---_1RA1LC_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17300_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0LE1LD_1RE1RF_---0RB_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17300_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0LE1LD_1RE1RF_---0RB_0LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17300_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0LE1LD_1RE1RF_---0RB_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17300_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0LE1LD_1RE1RF_---0RB_1LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17300_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0LE1LD_1RE1RF_---1LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17300_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0LE1RF_1RF---_1RA0LG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_17300_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LF_1RF0RB_0RE0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E F [0] [0] [1] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_17300_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LF_1RF0RB_0RE0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E F [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17300_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LB_---1LF_0RD1RA_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17300_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LB_---1LF_0RD1RA_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_17300_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LB_0RF1LE_---1RA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17300_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LD_1RA1RF_1RB0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17300_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0LE1LD_1RE1RF_---0RB_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17300_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0LE1LD_1RE1RF_---0RB_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
