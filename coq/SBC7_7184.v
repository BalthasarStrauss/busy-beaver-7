(* SBC7_7184.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7184) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7184_00 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD---_1LG0RE_0RF0RB_1RD0LE_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7184_01 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD---_1LG0RE_0RF0RB_1RD0LE_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7184_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD---_1LG0RE_0RF0RB_1RD1RD_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7184_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD---_1LG0RE_0RF0RB_1RD1RD_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7184_04 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LA_1LA0RG_0LC0RF_1LE1RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7184_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LA_1LB0RG_0LC0RF_1LE1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7184_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LC_1LD0LE_0RB1RF_1LA1RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7184_07 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LC_1LD0LE_0RB1RF_1LA1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7184_08 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LC_1LD0LE_0RB1RF_1RA1RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7184_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LC_1LD0LE_0RB1RF_1RA1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7184_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LC_1LD0LE_1LF1RF_1LA1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7184_11 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LC_1LD0LE_1LF1RF_1RA1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7184_12 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0RC_1LD0LA_1RF0RB_0LG0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7184_13 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0RF_1LA0LC_1LF0RB_0RG1LD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7184_14 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD---_0LC1LA_0RG0RF_0RE1RE_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
