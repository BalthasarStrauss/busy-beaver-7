(* SBC7_7187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_01 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1LA0LC_0RG0RB_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7187_02 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1LA1LF_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1RA0LC_0RG0RB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1RA0LC_0RG0RB_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_05 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1RA0LC_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_06 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1RA0LC_0RG0RB_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_07 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1RA0LC_0RG0RB_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7187_08 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0LB1LE_1RA1LF_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_09 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RD1LE_1LA0LC_0RG0RB_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_10 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RD1LE_1LA0LC_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_11 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RD1LE_1LA0LC_0RG0RB_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_12 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RD1LE_1LA0LC_0RG0RB_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RD1LE_1LA1LF_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7187_14 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_0RD1LE_1RA0LC_0RG0RB_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
