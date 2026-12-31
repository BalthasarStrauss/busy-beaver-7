(* SBC7_11007.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11007) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_11007_00 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LG_0LE0RB_1LC0LF_1LE---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_11007_01 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LG_1RE1RB_1LF0LA_---1LG_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11007_02 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RA_1RE0LC_1LF0LG_1RC0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11007_03 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RA_1RE0LC_1LF1LG_1RC0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11007_04 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RA_1RE0LC_1LF1LG_1RC0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11007_05 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RA_1RE0LG_1LF1RC_1RC0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11007_06 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RA_1RE0LG_1LF1RG_1RC0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11007_07 : ~halts (TM_from_str "1RB1RC_0RC0RB_0RD1RE_1LE1RF_0LF---_1RG0LC_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11007_08 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA0RE_---0LC_1RG0RD_0LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11007_09 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA0RE_---0LC_1RG0RD_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11007_10 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA0RE_---0LC_1RG1RD_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11007_11 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA0RE_1LA0LC_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11007_12 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA0RE_1LA0LC_0RD1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11007_13 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA0RE_1LA0LC_0RD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11007_14 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RF_0LA0RE_1LA0LC_0RD1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.
