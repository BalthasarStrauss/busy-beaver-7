(* SBC7_5836.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5836) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_5836_00 : ~halts (TM_from_str "1RB0RE_0RC0RB_0LD0LF_1LE0RG_1RA0LC_1LE0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_5836_01 : ~halts (TM_from_str "1RB0RE_0RC0RB_0LD1RA_1LE---_0LG0RF_1LD0RB_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5836_02 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LC0LD_1RE1LD_1RF1RA_0LG0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5836_03 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD0RA_1RA---_0LF0LF_1LG0LC_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5836_04 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD0RA_1RA---_1RF0LG_0LE0RA_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5836_05 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD0RA_1RA---_1RF0LG_0LE0RA_1LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5836_06 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LF_0LA0LF_0LC---_0RG0LB_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5836_07 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LF_0LA0LF_0LC---_0RG0LF_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5836_08 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LF_0LA0LF_0LC---_0RG1LD_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5836_09 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LF_0LA0LF_0LC---_0RG1RD_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5836_10 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LF_0LA0LF_0LC---_0RG1RD_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5836_11 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LG_0LA0LG_1LF---_1RD1RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5836_12 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_0LC---_0RG0LB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5836_13 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_0LC---_0RG0LB_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5836_14 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0LF_0LC---_0RG0LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
