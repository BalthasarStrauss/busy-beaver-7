(* SBC7_12197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12197_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RB_1RE0LC_1RA1LE_0LC0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12197_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RB_1RE0LC_1RA1LE_1RC0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12197_02 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RC_0RA0LE_1LB1LD_1RD0RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12197_03 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RE_1RG0LC_1LF0RG_0LC---_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12197_04 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RE_1RG0LE_0RG1RF_1LD---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12197_05 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LD_1LE0LC_1RA1LE_1RA0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12197_06 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LD_1RE0LC_1RA1LE_1RA0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12197_07 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1LE1RF_0LB1LE_0RD0RG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12197_08 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RG_1RE0LF_0LA0RB_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12197_09 : ~halts (TM_from_str "1RB1RG_0LB0RC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12197_10 : ~halts (TM_from_str "1RB1RG_0LB0RC_1LD1LC_1LE0RG_1RF0LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12197_11 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD1RA_1RE---_1LA1LF_1RC0LE_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12197_12 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0RF_1LE0RA_1LC---_1RD0LG_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12197_13 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD0LB_1RF1LE_0LC1LF_0RA0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12197_14 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD0LB_1RF1LE_0LC1RG_0RA0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
