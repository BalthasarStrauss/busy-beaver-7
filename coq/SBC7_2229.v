(* SBC7_2229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2229_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE1LA_0RD1LE_1RA0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2229_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE1LA_1RB1LE_1RA0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2229_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE1RA_1RB1LE_1RA0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2229_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE1RF_1RB1LE_1RA0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2229_04 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE1RF_1RD1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2229_05 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RD1LE_1RB1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2229_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE---_1RB1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2229_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE0LA_1RB1LE_1RA0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2229_08 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE0LE_1RB1LE_1RA0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2229_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE0RD_1LA0LB_0RC---_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2229_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE1LA_0RD1LE_1RA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2229_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE1LA_0RD1LE_1RA0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2229_12 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE1LA_1RB1LE_1RA0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2229_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1RE1RA_1RB1LE_1RA0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2229_14 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LA_1LE1RF_1RD1LE_1RA0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
