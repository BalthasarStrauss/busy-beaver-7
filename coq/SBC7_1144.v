(* SBC7_1144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE0LD_0RE0RF_0LB0RA_1RG---_0LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE0LD_0RE0RF_0LB0RA_1RG---_1LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE0LD_0RE0RF_0LB0RA_1RG---_1LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE0LD_0RE1RF_0LB0RA_0RG---_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE0LD_0RE1RF_0LB0RA_0RG---_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE0LD_0RE1RF_1LF0RA_0RG---_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_---1LE_0RF0RG_0LA1RE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_---1RE_0RF0RG_0LA1RE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_---1RE_0RF0RG_0LA1RE_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_---1RE_1RF0RG_0RG0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_---1RE_1RF0RG_1LC0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_---1RE_1RF0RG_1LC0RC_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_---1RE_1RF0RG_1LC1RE_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1144_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_---1RE_1RF0RG_1LD0RC_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1144_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_1RC1RE_0RF0RG_1LE1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.
