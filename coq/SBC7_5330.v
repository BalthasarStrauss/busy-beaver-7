(* SBC7_5330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5330_00 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_---1LE_0LF0LE_1RC1LE_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5330_01 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_---1LE_0LF0LE_1RC1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5330_02 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_---1LE_0LF0LE_1RC1LE_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5330_03 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_---1LE_0LF0LE_1RC1LE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5330_04 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_---1LE_0LF0LE_1RC1LE_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5330_05 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_1RC1LE_0LD0LF_0LD---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5330_06 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_1RC1LE_0LD0LF_0LD---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5330_07 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_1RC1LE_0LD0LF_0LD---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5330_08 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_1RC1LE_0LD0LF_0LD---_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5330_09 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_1RF1LE_0LD0LE_0RB---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5330_10 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RB1RD_1RF1LE_0LD0LE_0RB---_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5330_11 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RF1LD_0LE0RB_1RC0LC_1LD1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5330_12 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD0RA_0LE---_1LF0LA_1RC0LE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5330_13 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD0RA_0LE---_1LF0LA_1RC0LE_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5330_14 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD0RA_0LE---_1LF0LA_1RC1RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
