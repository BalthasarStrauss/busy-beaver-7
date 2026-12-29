(* SBC7_7148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1LE---_1RF1LG_0RC0RB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE0LG_1LA---_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7148_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE0LG_1LA1RF_1RC0RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE0LG_1LE1LA_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE0LG_1LE1RA_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_05 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE0LG_1RA---_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_06 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE0LG_1RE1LA_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_07 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LC_1RA---_0RG0RB_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_08 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1LA---_1RC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_09 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1LA0LA_1RC0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_10 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1LA0LC_1RC0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1LA1LC_1RC0RB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_12 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1LA1RC_1RC0RB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7148_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1LA1RF_1RC0RE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7148_14 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1LE1LA_1RC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
