(* SBC7_7008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_00 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LD_1LE0RG_1LA1LB_0LD0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_01 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LD_1LE0RG_1RA0LD_0LD0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_02 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LD_1LE0RG_1RA0LD_1RB0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_03 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LD_1LE0RG_1RA0LD_1RB0RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_04 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LD_1LE0RG_1RA1LB_0LD0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_05 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LE_1LC0RA_1LD1LG_1LA0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_06 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LE_1LC0RG_0LA0LD_0RB0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_07 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LE_1LC0RG_0LA0LD_0RB0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_08 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LE_1LC0RG_0LA0LD_1LA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_09 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LE_1LC0RG_0LF0LD_1LA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_10 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0RG_1LE0RA_1LA0LD_0LD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_11 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0RG_1LE0RA_1RA0LD_0LD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7008_12 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1LE_0LE---_1RA0LC_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_13 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1LE0RA_1LA0LD_0LD0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7008_14 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1LE0RA_1RA0LD_0LD0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
