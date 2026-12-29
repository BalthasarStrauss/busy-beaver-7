(* SBC7_7137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF1LD_1LA0RG_1RC0RB_---1RA_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF1LD_1LA0RG_1RC0RB_---1RG_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF1LD_1RA0RG_1RC0RB_---0RG_0LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF1LD_1RA0RG_1RC0RB_---1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF1LD_1RA0RG_1RC0RB_---1RA_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF1LD_1RA0RG_1RC0RB_---1RG_0LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LF1LD_1RA0RG_1RC0RB_---1RG_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_07 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LG1LD_1RA0LB_0RF0RB_0LD0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LG1LD_1RA0LB_0RF0RB_0LD0LB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LG1LD_1RA0RF_0RF0RB_0LD0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LG1LD_1RA0RF_0RF0RB_0LD0LB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LG1LD_1RA0RF_0RF0RB_0LD0LB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA0LD_1RE1LF_1RC0RB_---1LG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7137_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA0LD_1RE1LF_1RC0RB_---1LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7137_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RA0LD_1RE1LF_1RC0RB_---1LG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
