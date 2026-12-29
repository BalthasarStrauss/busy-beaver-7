(* SBC7_7141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB0LD_1RE1LF_1RC0RB_---1LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB0LD_1RE1LF_1RC0RB_---1LG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB0LD_1RE1LF_1RC0RB_---1LG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0LB_0RF0RB_1RG0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7141_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0LB_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0LB_0RF0RB_1RG0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0LF_1RC0RB_---1RG_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_07 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0LF_1RC0RB_0RG1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0RF_0RF0RB_0RG0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0RF_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0RF_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0RF_0RF0RB_1RG0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0RF_1RC0RB_0LG0LF_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7141_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0RF_1RC0RB_1LG0LF_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7141_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA1RF_1RC0RB_---0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
