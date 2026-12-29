(* SBC7_3053.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3053) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_3053_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RE_0LC1LE_0RA0RG_1RB---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3053_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RE_1LA1LE_0RF0RA_1RB0LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3053_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RE_1LA1LE_0RF0RA_1RB0LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3053_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0LE0LD_0RC0LC_1RG---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_3053_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC0LF_0RG---_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_3053_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC0LF_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_3053_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1LF_0RG---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_3053_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1LF_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_3053_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1RA_0RG---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_3053_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1RA_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_3053_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1RA_0RG---_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_3053_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1RA_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_3053_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LA1LE_0LC0LF_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_3053_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LA1LE_0LC0LF_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_3053_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LA1LE_0LC1LF_0RG---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
