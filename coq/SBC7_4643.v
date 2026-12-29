(* SBC7_4643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4643_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LD_1LE1RB_1RF0LC_---0RA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4643_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LD_1LE1RB_1RF0LC_---0RA_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4643_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LD_1LE1RE_0LF0LF_1RA1LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC0LF_1LF---_1RA0LC_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC0LF_1LF---_1RA0LC_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC0LF_1LF---_1RA0LC_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_06 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC0LF_1LF---_1RA0LC_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_07 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC0RE_1LF0LC_1RA0LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_08 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC0RF_1LF0LC_1RA0LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_09 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC1RB_1LF---_1RA0LC_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_10 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC1RB_1LF---_1RA0LC_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_11 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC1RB_1LF---_1RA0LC_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC1RB_1LF---_1RA0LC_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC1RE_1LF0LC_1RA0LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4643_14 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0RC1RE_1LF0LC_1RA1RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.
