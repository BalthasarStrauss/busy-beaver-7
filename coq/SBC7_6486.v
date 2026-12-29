(* SBC7_6486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6486_00 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0LE_1LB---_0LF1LE_1RF1RB_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6486_01 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0LE_1LB---_0LF1LE_1RF1RB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6486_02 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0LE_1LB---_0LF1LE_1RF1RB_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6486_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0LE_1LE---_0LF1LE_1RF1RB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6486_04 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0LE_1LE---_0LF1LE_1RF1RB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6486_05 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LC0LD_0LF1LE_0LD0LD_1RF1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6486_06 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD---_0LB1LE_1RA1LD_0LE0LE_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6486_07 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD---_0LB1LE_1RA1LD_0LG0LE_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6486_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD---_0LB1LE_1RA1LD_1LG0LE_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6486_09 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LB_1LE0LD_1RF1LD_---0RB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6486_10 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LC_0RE1LC_1RF1LE_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6486_11 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LC_1LE1LC_1RA0RD_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6486_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LC_1LE1LC_1RA1LD_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6486_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LC_1RF1LE_1LD0LC_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6486_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LC_1RF1LE_1LD0LE_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
