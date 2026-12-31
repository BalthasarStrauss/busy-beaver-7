(* SBC7_10484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10484_00 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LC_1LE1RD_1RF0LD_---0RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_10484_01 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LF_1RE0LC_1RG1RF_0LD1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_10484_02 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RA_1LE0LC_1RC0RF_---0LE_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10484_03 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RA_1LE0LC_1RC0RF_---0LE_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_10484_04 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RA_1LE0LC_1RC0RF_---0LE_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_10484_05 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RA_1LE0LC_1RC0RF_---0LE_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_10484_06 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RA_1LE0LC_1RC1RF_---1LD_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10484_07 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RA_1LE0LC_1RC1RF_---1LD_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_10484_08 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RA_1LE0LC_1RC1RF_---1LD_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_10484_09 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RA_1LE0LC_1RC1RF_---1LD_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010010 d1a=- *)
Lemma sbc7_10484_10 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RE_1LE0LF_0RA0LF_1LC0LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10484_11 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RE_1RE1LE_0LC1RF_0RE0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_10484_12 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RF_0LE0LB_1LG1RB_0LD---_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10484_13 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LD_1LE0RA_1LF0LC_0RA0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10484_14 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LD_1LE0RA_1LF0LC_0RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
