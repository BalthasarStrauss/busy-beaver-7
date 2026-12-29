(* SBC7_6487.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6487) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6487_00 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LD_---1LE_0LF1LE_1RF1RB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6487_01 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_---1LE_0LF1LE_1RF1RB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6487_02 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_---1RE_0LF1LE_1RF1RB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6487_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_0LE0LE_0LF1LD_1RF1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6487_04 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RA0LE_0LC0LF_0RA1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6487_05 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RA0LE_0LC0LF_0RA1RC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6487_06 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RA1LC_1LD1RC_0LA1RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6487_07 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RA1LC_1LD1RE_0LA1RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6487_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RF1LC_1LD0LE_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6487_09 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RF1LC_1LD0RC_---0RB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6487_10 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RF1LC_1LD0RC_---0RB_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6487_11 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RF1LC_1LD0RE_---0RB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6487_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RF1LE_1LD0LC_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6487_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RF1LE_1LD0LE_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6487_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LG_1RA0LE_1LB0LF_0RA---_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
