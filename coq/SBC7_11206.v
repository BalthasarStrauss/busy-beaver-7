(* SBC7_11206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11206_00 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0LG_0LA0LE_1LD1LF_0RA1LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_11206_01 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RA_0RC0LE_1LF1RC_0LA0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_11206_02 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RA_0RC0LE_1LF1RF_0LA0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_11206_03 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RA_1LB0LE_1LF1RC_0LA0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_11206_04 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RA_1LB0LE_1LF1RF_0LA0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_11206_05 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RA_1RC0LE_0RF1LE_1RA0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11206_06 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RB_1LE0LC_0LF1LE_1RA---_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11206_07 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RB_1RE0LC_0LF1LE_1RA---_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11206_08 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RE_1RG0LE_0RG0RF_0LB---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11206_09 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RE_1RG0LE_0RG0RF_1LG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11206_10 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RE_1RG0LE_0RG1RF_0LA---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11206_11 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RE_1RG0LE_0RG1RF_1LD---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11206_12 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RG1LE_0RE0LF_0RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11206_13 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1LE_0LA0LC_0RA0RF_0RA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11206_14 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1LE_0LA0LC_0RA0RF_1LB0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.
