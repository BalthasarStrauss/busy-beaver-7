(* SBC7_10431.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10431) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10431_00 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RA_0RB1RE_1LF0LC_---0LA_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10431_01 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RA_0RB1RE_1LF0LD_---0LA_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10431_02 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0LA_0LE0RA_1LF---_0RA1LB_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10431_03 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0LA_0LE0RA_1LF---_1RD1LB_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=11 d1a=1 *)
Lemma sbc7_10431_04 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_1RE0LG_0RF1RB_0LG---_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=11 d1a=1 *)
Lemma sbc7_10431_05 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_1RE0LG_0RF1RB_1LC---_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10431_06 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_1RE1LF_0LD---_1RF0LA_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10431_07 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_1RE1LF_1LD---_1RF0LA_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10431_08 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RB_1RE0LA_0LF---_1RD0LA_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10431_09 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RB_1RE0LA_0LF---_1RF0LA_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10431_10 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RB_1RE0LA_1LE1RF_---1LD_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10431_11 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RB_1RE0LA_1LF---_1RD0LA_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10431_12 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RB_1RE0LA_1LF---_1RF0LA_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10431_13 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RB_1RE0LA_1RF0LA_0LG---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10431_14 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RB_1RE0LA_1RF1RG_0LG---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.
