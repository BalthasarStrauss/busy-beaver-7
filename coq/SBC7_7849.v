(* SBC7_7849.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7849) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_00 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LC---_1RA1LE_0RB0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LC0LG_1RA1LE_0RB0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_02 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LE---_1RA1LE_0RB0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_03 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LE---_1RA1LE_0RB0RG_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_04 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LE---_1RA1LE_0RB0RG_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_05 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_0LE---_1RA1LE_0RB0RG_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_06 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_07 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=1011 *)
Lemma sbc7_7849_08 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_09 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_10 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7849_11 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0LE_1LC---_1RA1LE_0RB0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7849_12 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0RC_1LE0RG_1LB0LE_0LE1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7849_13 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0RC_1LE0RG_1LB0LE_1RD1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7849_14 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0RC_1LE0RG_1LB0LE_1RE1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
