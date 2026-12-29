(* SBC7_7138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA0LD_1RE1LF_1RC0RB_---1LG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1LA0LB_0RF0RB_1RG0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1LA0LB_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1LA0LB_0RF0RB_1RG0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1LA0LB_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1LA0RF_0RF0RB_0RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1LA0RF_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_07 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1LA0RF_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1LA0RF_0RF0RB_1RG0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0LB_0RF0RB_1RG0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0LB_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0LB_0RF0RB_1RG0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0LB_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0LG_0RF0RB_0LD0LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7138_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA1LD_1RA0RF_0RF0RB_0RG0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
