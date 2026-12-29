(* SBC7_1147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1147_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_0RB0LC_1RC0LF_1LG1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_0RF0LC_1RC---_0LG0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_02 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_0RF0LC_1RC---_1LG0RE_1RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1LF0LC_1RC1LG_0RF1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0LF_---0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0LF_---1RG_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0LF_0LB0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0LF_1LG1RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0LF_1RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0RF_0LF0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0RF_0LG---_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_11 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0RF_0LG0RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_12 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC1LF_---0LG_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_13 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC1LF_---0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1147_14 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC1LF_---0RG_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
