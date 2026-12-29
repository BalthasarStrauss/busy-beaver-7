(* SBC7_7002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7002) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7002_00 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD1RF_0LE0RG_1RB0LB_0RD1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7002_01 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7002_02 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD1RG_1RE0RB_0LE1LF_1RC0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7002_03 : ~halts (TM_from_str "1RB1LA_0RC1RD_1RD0LE_0RE0RB_0LF---_1LC0LG_1RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7002_04 : ~halts (TM_from_str "1RB1LA_0RC1RD_1RD0LE_0RE0RB_0LF---_1LC1RG_1RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7002_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LC1LD_1RA0LG_1RF0RF_1RD1RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7002_06 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LC1LD_1RA0LG_1RF0RF_1RD1RE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7002_07 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LD1LA_1LC---_0RG0RF_0RE1RE_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7002_08 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LD1LA_1LC---_0RG0RF_0RE1RE_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7002_09 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LD1RA_1LC---_0RG0RF_0RE1RE_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7002_10 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LD1RA_1LC---_0RG0RF_0RE1RE_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7002_11 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0LC_1LF0RB_0RG0LG_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7002_12 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0LC_1LF0RB_1RF0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7002_13 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0LE_1LF0RB_0RD0LG_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7002_14 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0LE_1LF0RB_0RD0LG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
