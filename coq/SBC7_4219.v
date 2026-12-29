(* SBC7_4219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RE_1LB0RG_1LA0RC_1RA0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RE_1LB0RG_1LA0RC_1RD0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RE_1LB1RG_1LA0RC_0RE0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RE_1LB1RG_1LA0RC_1RA0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RE_1LB1RG_1LA0RC_1RD0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_0LE0RB_1LA---_1LC0LD_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_06 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1LC1RE_0LA---_1LA1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_07 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1RE0LC_0LA---_1LA1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1RE0LC_0LA---_1RD1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1RE0LF_0LA---_1LA1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1RE0LF_0LA---_1RD1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1RE0LF_0LD---_1LA1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1RE0LF_0LD---_1RD1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1RE1LF_0LD---_1RA1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4219_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1RE1RE_0LA---_1LA1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
