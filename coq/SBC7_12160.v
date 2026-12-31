(* SBC7_12160.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12160) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12160_00 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD0LF_0LE---_1LG1LB_0RA0RD_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12160_01 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD0LF_0LE---_1LG1LB_0RA1LG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12160_02 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0RA_1RE0LD_1LB0LE_0RC1LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12160_03 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0RA_1RE0RC_1LB0LC_0RC1LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12160_04 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0RA_1RE1RE_1LB0LC_0RC1LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_12160_05 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0RC_1LA1LE_0RA0LC_1RG---_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_12160_06 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0RG_1LA1LE_0RA0LC_1RG---_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_12160_07 : ~halts (TM_from_str "1RB1RF_1RC0RF_0RD0RG_1LC0LE_1LA---_0RB1LG_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12160_08 : ~halts (TM_from_str "1RB1RF_1RC0RF_0RD1LD_1RE0LG_1LC0RA_0RE---_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_12160_09 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0LE_1RF0LC_0LB0RG_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12160_10 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12160_11 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC0LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12160_12 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC1LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12160_13 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LG1LE_---1RB_0RC0LF_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12160_14 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LG1LE_---1RB_0RC1LD_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
