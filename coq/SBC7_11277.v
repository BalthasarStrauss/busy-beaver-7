(* SBC7_11277.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11277) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11277_00 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RF_0LE---_0LA1LE_0RG0RD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11277_01 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RF_0LE---_0LA1LE_0RG0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11277_02 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RG_0LE0RG_0LB1LF_0LA---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11277_03 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1RE_1LC---_0RG0LF_0LA1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11277_04 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1RF_0LE---_0LA1LE_0RG0LA_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11277_05 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1RF_0LE---_0LA1LE_0RG0LC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11277_06 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1RF_0LE---_0LA1LE_0RG0LE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11277_07 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1RF_0LE---_0LA1LE_0RG0RD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11277_08 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1RF_0LE---_0LA1LE_0RG0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11277_09 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD1RF_0LE---_0LA1LE_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=2 d0=010110 d1=010111 d1a=- *)
Lemma sbc7_11277_10 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD0RE_1LE0LF_1RA0LD_1RE1LG_0LE---") c0.
Proof. solve_sbc7_vm 25000%N 2%nat G C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=1 *)
Lemma sbc7_11277_11 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD0RF_1LE0LB_0LF0LD_1RA1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_11277_12 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD0RF_1LE0LB_1LF0LD_1RA1RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_11277_13 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD0RF_1LE0LD_0LF0LD_1RA1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_11277_14 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD0RF_1LE0LF_0LF0LC_0RA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
