(* SBC7_11830.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11830) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11830_00 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_1RE1LE_0LF0RG_1LB0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11830_01 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LC0RB_1RE0RA_1LA0LF_---0LG_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11830_02 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LC0RB_1RE0RA_1LA0LF_---0LG_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11830_03 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD---_0LB1RE_0RG0LF_1LA1LF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11830_04 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RA_0LA1LA_1RG0LF_---1LD_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11830_05 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RA_0RC0LE_1RG0LF_1LB0LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11830_06 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RA_0RC0LE_1RG0LF_1LB0LF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11830_07 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RA_0RC1LA_1RC1RF_---1LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11830_08 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RA_0RC1LE_1RC1RF_---1LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11830_09 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RF_0LA1LA_1RD0LF_1RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_11830_10 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RF_1LG1LA_---0LF_0RA0LC_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_11830_11 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RF_1LG1LA_---0LF_0RA0LC_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_11830_12 : ~halts (TM_from_str "1RB1RE_1RC0RD_1RD0LF_0LE0RG_1LB1RF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11830_13 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD---_1LE0RE_0RF0LE_1LC1RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11830_14 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD---_1LE0RE_0RF0LE_1LC1RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
