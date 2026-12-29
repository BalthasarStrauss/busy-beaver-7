(* SBC7_2413.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2413) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2413_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1LD1RC_---0RA_0RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2413_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1LD1RC_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2413_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1LD1RE_---0RA_0RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2413_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1LD1RE_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2413_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1RF0LC_1LC0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2413_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1RF0LC_1LF0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2413_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1RF0LD_1LC0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2413_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1RF0LE_1LC0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2413_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1RF0LE_1LF0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2413_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF1LE_0RE1LC_0LC1RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2413_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF1LE_1LD1LC_0LC1RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2413_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF1LE_1LD1LC_0LE1RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=101 d1a=- *)
Lemma sbc7_2413_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RG1LE_0RG1LF_1LD1LB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_2413_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RG1LE_1RG1LF_1LD1LB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2413_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RD_0RB0RE_0LF1LE_0LC1LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
