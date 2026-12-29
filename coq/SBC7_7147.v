(* SBC7_7147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_0RC0LG_1RA1RG_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_1RE0LG_1LA1RG_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_1RE0LG_1RA1RG_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LG0LD_1RE1LC_1LA1RB_1RC0RB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LG0LD_1RE1LC_1RA0LE_1RC0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_05 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LG0LD_1RE1LC_1RA1RB_1RC0RB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_06 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RA0LD_0LE---_1LC0RD_0RG0RB_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_07 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RA0LD_0LE---_1RD1LC_0RG0RB_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_08 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RA1LD_0RE---_1RG0LF_0LG0RB_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_09 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_0LE1LG_1LA0LB_1RC0RB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_10 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1LE---_0RB1LG_0RC0RB_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1LE---_0RB1LG_0RC0RB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_12 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1LE---_1LB1LG_0RC0RB_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1LE---_1LB1LG_0RC0RB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7147_14 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1LE---_1RF1LG_0RC0RB_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
