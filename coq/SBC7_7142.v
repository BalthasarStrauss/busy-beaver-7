(* SBC7_7142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0LB_0RF0RB_1RG0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0LB_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0LB_0RF0RB_1RG0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0LB_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0LF_1RC0RB_---1RG_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0LF_1RC0RB_0RG1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0LG_0RF0RB_0LD0LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_07 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0RF_0RF0RB_0RG0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0RF_0RF0RB_0RG0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7142_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0RF_0RF0RB_0RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0RF_0RF0RB_0RG0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0RF_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0RF_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7142_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0RF_0RF0RB_1RG0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7142_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1RA0RF_1RC0RB_0LG0LF_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
