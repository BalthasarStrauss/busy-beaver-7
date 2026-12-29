(* SBC7_6930.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6930) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6930_00 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0RF_1LB1RD_---1LF_1RA0LD_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6930_01 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD1LE_1RF1LC_0LD---_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_6930_02 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD1RF_---1LE_1RG0LF_1LB0LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [1;0;0;1;0;0] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6930_03 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD0LF_1LE---_0RF0RA_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6930_04 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD0LF_1LE---_1RC0RA_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6930_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD1LD_1LA0RG_1LF1RC_---0LC_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6930_06 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD1LE_1LE1RB_0LF0RA_1RG0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_6930_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD1RA_0LE0LA_1LB1RF_1LD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6930_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD1RA_0LE0LA_1RF0LB_1LD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_6930_09 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD1RA_0LE0LA_1RF1RF_1LD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6930_10 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD---_1LB0LE_1RG1LF_1LA0LD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_6930_11 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RF_1LA0LB_0LF0RE_0RA0LC_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6930_12 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1LG_0LA1RE_0RG0RF_1LG---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6930_13 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD---_0LE0LF_0RA0LF_1RG1LF_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6930_14 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LE_0LC0LF_1RG1LD_0LE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
