(* SBC7_1138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_0RF0RG_0LA1LC_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_0RF0RG_0LA1RE_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_0RF0RG_1RG1RA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_0RF0RG_1RG1RA_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_0RG0RE_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1138_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_0RG1RA_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_0RG1RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_1LC0LC_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_1LC0LG_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_1LC0RE_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_1LC0RE_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1138_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_1LC1RE_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_1LD0RE_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1138_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_1LD1RA_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1138_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_---1RE_1RF0RG_1LD1RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
