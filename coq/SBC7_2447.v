(* SBC7_2447.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2447) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2447_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RA1RF_0RA0RG_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2447_01 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RA1RF_0RA0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2447_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RA1RF_0RA0RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2447_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RA1RG_0RA0RG_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2447_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2447_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2447_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0RD1LE_1LG1LF_0RA0RB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2447_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0RE1LE_1RG1LF_0RA0RB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2447_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_1LE1LA_1RF1LE_0RA1RG_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2447_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_1LE1LA_1RF1LE_0RA1RG_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2447_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_1LE1LA_1RF1LE_0RA1RG_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2447_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_1LE1LA_1RF1LE_0RA1RG_1LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2447_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_1RE1LE_1RG1LF_0RA0RB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_2447_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD0RD_1LE0LC_1LA---_1RC1RG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2447_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD0RE_1RA1LD_1LC---_0RB0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
