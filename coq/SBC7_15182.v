(* SBC7_15182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15182_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RB0LD_1LC0LB_1LF1RA_0RE0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15182_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RB0LD_1LC0LD_1LF1RA_0RE0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15182_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RC1LD_0RE1RF_0RF0LB_0LB0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15182_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RC1LD_0RE1RF_0RF0LE_0LB0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15182_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LC_1LB0RF_1RA0LB_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15182_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LC_1LB1LF_1RA0LB_---1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15182_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LC_1LB1RF_1RA0LB_1LD0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15182_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LC_1LB1RF_1RA0LB_1LF1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15182_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LC_1LD0RE_1RA0LF_1LC---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_15182_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LE_1LC1RB_---1RG_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D G [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15182_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0RE1RA_0RF0LB_0LB0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15182_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0RE1RA_0RF0LB_0LB0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15182_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0RE1RA_0RF0LB_0LB0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15182_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0RE1RA_0RF0LB_1LD0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15182_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0RE1RA_0RF0LB_1LD0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
