(* SBC7_7197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC---_0RE1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC---_0RE1LF_1RA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7197_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC---_0RF1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_03 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC---_0RF1LF_1RA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7197_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC---_1RF1LC_1LA1RG_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_05 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC---_1RG1LF_1LC1RG_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_06 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC0RF_1RG1LD_---1LE_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_07 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RE_0LA0RF_0LD---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_08 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_0LA1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_09 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_0LB1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_10 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_0LD0RE_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_11 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_0LD1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_12 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_0RB1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_13 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_0RC1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7197_14 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_0RE1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
