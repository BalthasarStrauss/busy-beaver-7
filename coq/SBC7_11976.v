(* SBC7_11976.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11976) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11976_00 : ~halts (TM_from_str "1RB1RF_0RC1RC_0LD0RA_1LE0RB_1RC0LF_1LE1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11976_01 : ~halts (TM_from_str "1RB1RF_0RC1RC_0LD0RA_1LE0RB_1RC0LF_1LE1LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11976_02 : ~halts (TM_from_str "1RB1RF_0RC1RC_0LD0RA_1LE0RB_1RC0LF_1LE1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11976_03 : ~halts (TM_from_str "1RB1RF_0RC1RC_0LD0RA_1LE0RB_1RC0LF_1LE1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11976_04 : ~halts (TM_from_str "1RB1RF_0RC1RC_0LD0RA_1LE0RG_1RC0LF_1LE1RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11976_05 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD0RB_1LE1RA_0LF1RF_1LA0LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11976_06 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD1RC_1LE0RB_1RA---_1LA0LG_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11976_07 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RA_1LE0RB_1LA1LF_0RG0RE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11976_08 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RA_1LE0RB_1LA1LF_0RG0RG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11976_09 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD0RA_1LE0RB_1LA1LF_1RE0RG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_11976_10 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD1RA_1LE0RB_1LA1LF_0RG0RE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_11976_11 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD1RA_1LE0RB_1LA1LF_0RG0RG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_11976_12 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD1RA_1LE0RB_1LA1LF_1RE0RG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11976_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_0RE0RG_1LE0RA_1LG0LA_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11976_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_0RE1RG_1LE0RA_1LG0LA_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
