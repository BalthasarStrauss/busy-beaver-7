(* SBC7_7186.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7186) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7186_00 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LE_1LC0RF_1RG1LD_---1LE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7186_01 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LE_1LC1RF_1RG1LD_---0RB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7186_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LE_1LC1RF_1RG1LD_---0RB_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7186_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LE_1LC1RF_1RG1LD_---0RB_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7186_04 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0RF_0LA0LA_0RD0LD_1RB0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7186_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0RF_0LA0LA_1RB0LD_1RB0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7186_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0RF_0LE0LA_1RB0LD_1RB0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7186_07 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD1LF_1LA1RE_1RF0RD_0RG0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7186_08 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD1LF_1LA1RE_1RF0RD_1RG0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7186_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD1LF_1LA1RE_1RF0RD_1RG0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7186_10 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LC0LD_---1LE_1RA0LD_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7186_11 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7186_12 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7186_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7186_14 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
