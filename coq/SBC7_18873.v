(* SBC7_18873.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18873) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18873_00 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18873_01 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18873_02 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18873_03 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18873_04 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RD1RE_1RF0RA_1RG0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_18873_05 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LF1LD_1RB0LG_0RF0LE_1RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18873_06 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RG1LD_0LE0LC_1RA1RF_1LD---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18873_07 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD1RA_1RB0LD_---0RF_1RG0RA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18873_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD1RA_1RB0LD_---0RF_1RG0RA_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18873_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LG0LD_0LE1LD_1RA1RF_1RC0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18873_10 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LG0LD_0LE1LD_1RA1RF_1RC0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18873_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_---0LD_0LE1LD_1RE1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18873_12 : ~halts (TM_from_str "1RB0RB_1LC1RF_---0LD_0RE1RB_1LF0LB_0LG0RA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18873_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1LD_0LE1LD_1RE1RF_0RG0RA_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18873_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1LD_0LE1LD_1RE1RF_0RG0RA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
