(* SBC7_7013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7013_00 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC---_1RF1LC_1LA1RG_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_01 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC0RA_1LF---_1LA0LE_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_02 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC0RA_1LF---_1RA0LE_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_03 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC0RF_1LD0RB_---1LA_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_04 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC0RF_1LD0RB_---1LA_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_05 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC0RF_1LD1LB_---1LA_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_06 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC0RF_1LD1LB_---1LA_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_07 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC1RF_1LC---_0LA0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_08 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC1RF_1LC0RA_0LA---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_09 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC1RF_1LD0RB_---1RG_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_10 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC1RF_1LD1LB_---1RG_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_11 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LC1RF_1LD1LF_---1RG_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_12 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LE---_1LF1LB_1LC0RA_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_13 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0LE---_1LA0LF_1LE0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7013_14 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
