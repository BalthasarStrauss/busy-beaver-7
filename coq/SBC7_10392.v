(* SBC7_10392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10392_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LD_1LC0RA_1RA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10392_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LD_1LD0RA_1RA0LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10392_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LD_1LD0RA_1RA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10392_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LD_1RB0RA_1RA1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10392_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LD_1RD0RA_1RA1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10392_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LD_1RF0RA_1RA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10392_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LE_1LC0RA_1RA0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10392_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LE_1LC0RA_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10392_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LE_1LC0RA_1RA0LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10392_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LE_1LC0RA_1RA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10392_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0LE_1LF0RA_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10392_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0RB_---0RA_1RA0LB_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10392_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0RB_---0RA_1RA0LD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10392_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0RB_---0RA_1RA1RG_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10392_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC0RD_---0RA_1RA0LB_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
