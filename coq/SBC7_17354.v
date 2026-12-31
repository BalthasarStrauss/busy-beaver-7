(* SBC7_17354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17354_00 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0RA_1LB1LE_1RG0RF_---0LC_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17354_01 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17354_02 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17354_03 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_0RF1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17354_04 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_1LE1RE_1LB0LE_0RD0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [0;0] [1] [0;0;1;1] [0;1;1;1] [0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17354_05 : ~halts (TM_from_str "1RB1RG_1RC1RF_0RD0RA_1LE1RC_0LF0RC_0RA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17354_06 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LC0LD_1LE1RC_1RE1RA_---0RA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17354_07 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD---_0LA0LE_1LA0RF_1RE1RD_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17354_08 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RA_1LE1RD_1RC0LD_---0RA_0LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17354_09 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD---_1LE0RF_1LA0LB_0RA1LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17354_10 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0LE_0LC1RA_1LC1RE_---0RA_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17354_11 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0LE_0LE1RA_1LC1RE_---0RA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17354_12 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD0LE_1LC1RA_1LC1RE_---0RA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17354_13 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD1RA_1LE1RD_1RC0LD_---0RA_0LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17354_14 : ~halts (TM_from_str "1RB1RG_1RC1RG_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
