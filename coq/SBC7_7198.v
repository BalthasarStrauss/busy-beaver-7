(* SBC7_7198.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7198) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_1LB1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_1LC1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_1RC1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_03 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_1RE1LC_0LA---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_1RG1LD_---0RB_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_05 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_1RG1LD_---0RB_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_06 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_1LC1RF_1RG1LD_---1LB_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_07 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0LE---_1LA0LF_0RB1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_08 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0LE---_1LA0LF_0RE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_09 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0LE---_1LA0LF_0RF1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_10 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_11 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0LE---_1LA0LF_1RE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_12 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0LE---_1LA0LF_1RF1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_13 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0LE---_1RA0LF_0LE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7198_14 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0LE---_1RA0LF_0RB1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
