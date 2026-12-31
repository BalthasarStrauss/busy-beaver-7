(* SBC7_15085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15085) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15085_00 : ~halts (TM_from_str "1RB0RF_1RC1RD_0LD0LG_1RF1LE_1RG0LC_0RA---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15085_01 : ~halts (TM_from_str "1RB0RF_1RC1RD_0RD0LA_1LE0LG_0LB0RF_0RC0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15085_02 : ~halts (TM_from_str "1RB0RF_1RC1RD_1RD1RE_0LC0RB_1LF---_1LA0LG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15085_03 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD---_1LE0LB_1LA1RG_0RE0LD_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15085_04 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD---_1LE1RE_1LA1RG_0RE0LD_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_15085_05 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1RF_1LB0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15085_06 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD1RG_0LE0RC_0LA0RF_1LD---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15085_07 : ~halts (TM_from_str "1RB0RF_1RC1RF_0LD---_1LA1LE_0RA0LD_1RG0LB_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15085_08 : ~halts (TM_from_str "1RB0RF_1RC1RF_0LD---_1LE1RD_1RB0LD_1RG1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15085_09 : ~halts (TM_from_str "1RB0RF_1RC1RF_0LD---_1RB0LE_1LD1RE_1LB1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15085_10 : ~halts (TM_from_str "1RB0RF_1RC1RF_0LD---_1RB0LE_1LD1RE_1RG1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15085_11 : ~halts (TM_from_str "1RB0RF_1RC1RF_0LD0RA_0RB1RE_1LB0LC_0LA1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15085_12 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD---_1LE1RD_1RB0LD_1LB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15085_13 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD---_1LE1RD_1RB0LD_1RG1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15085_14 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD---_1RB0LE_1LD1RC_1RG1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
