(* SBC7_20059.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20059) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20059_00 : ~halts (TM_from_str "1RB1RB_1RC---_1LD1RD_0RF0LE_1LG1LD_1RC0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20059_01 : ~halts (TM_from_str "1RB1RB_1RC---_1LD1RF_0LE1LE_0LG0RF_0RG0LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20059_02 : ~halts (TM_from_str "1RB1RB_1RC0LB_1LD1RF_1LB1RE_---0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20059_03 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE1RB_0LB0RF_0LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20059_04 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE0LF_0LB1RD_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20059_05 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1LF_0LB0RF_0RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20059_06 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1LF_0LB0RF_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20059_07 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1LF_0LB0RG_0RA---_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20059_08 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1RF_0LB0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20059_09 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_0RE1RG_1LB---_0LB0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20059_10 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE0LG_0LB0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20059_11 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE0LG_0RC0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20059_12 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE1LG_0LB0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20059_13 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE1LG_0RC0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20059_14 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1RE1RG_1LF---_0LB0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.
