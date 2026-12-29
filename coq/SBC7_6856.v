(* SBC7_6856.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6856) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6856_00 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB1LD_1LB1RD_1RA---_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6856_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_1RF1LB_0LB0RC_---0RA_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6856_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_1RF1LB_0LB1RB_0RC0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6856_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_1RF1LB_0LB1RF_0RC0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6856_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_---0LE_0LF1LE_1RB1RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6856_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_---0LE_0LF1LE_1RB1RA_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6856_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_---0LE_0LF1LE_1RB1RF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6856_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_---0LE_0LF1LE_1RF1RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_6856_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RB_1RG1LC_---0LF_0RB0LA_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_6856_09 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RF_1LB0LE_1RE1LC_---0RA_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6856_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD---_0LB1RA_0LF1LE_0RD1RA_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6856_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD---_0LB1RA_0LF1LE_0RD1RA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6856_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD---_0LB1RA_0LF1LE_1RC1RA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6856_13 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD---_0LD0LB_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6856_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD---_0LD1LB_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
