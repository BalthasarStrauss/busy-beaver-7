(* SBC7_7803.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7803) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7803_00 : ~halts (TM_from_str "1RB1LC_1LC1RD_0RD0LD_1RE0LA_0RB0LF_0RG0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7803_01 : ~halts (TM_from_str "1RB1LC_1LC1RD_0RD0LD_1RE0LA_0RB1LF_---0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7803_02 : ~halts (TM_from_str "1RB1LC_1LC1RD_0RF0LD_1RE0LA_0RB0LG_0RE0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7803_03 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RE0RA_0RF0LB_1LG0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_7803_04 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0RB_0RE1RB_1RF0LF_1LE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_7803_05 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0RB_0RE1RB_1RF0LF_1LE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7803_06 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RF0LD_0RE0LA_0LC0RF_0RB1LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7803_07 : ~halts (TM_from_str "1RB1LC_1LC1RE_---1LD_0LE1LB_1RF0LA_0RG0RF_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7803_08 : ~halts (TM_from_str "1RB1LC_1LC1RE_---1LD_0LE1LB_1RF0LA_0RG0RF_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7803_09 : ~halts (TM_from_str "1RB1LC_1LC1RE_---1LD_0LE1LB_1RF0LA_0RG0RF_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7803_10 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LD_1RA0LG_1RF1RA_0RB0RF_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7803_11 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LD_1RC0LE_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7803_12 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0RA_0LE0LA_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7803_13 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0RA_0LE0RF_1RF0LA_0RG---_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7803_14 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0RA_0LE1LB_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
