(* SBC7_11909.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11909) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11909_00 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0RB0LG_0RA0LE_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11909_01 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0RB1LE_0RA---_0RG0LB_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11909_02 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0RB1LE_0RA---_0RG0LB_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11909_03 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0RB1LE_0RA---_0RG0LC_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11909_04 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0RB1LE_0RA---_0RG0LC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11909_05 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0RB1RF_0RA---_0RG0LB_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11909_06 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0RB1RF_0RA---_0RG0LB_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11909_07 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0RB1RF_0RA---_0RG0LC_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11909_08 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_0RB1RF_0RA---_0RG0LC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11909_09 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_1LA0LB_1RA0LB_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11909_10 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_1LA0LB_1RA0LF_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11909_11 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1LD_1LA0LB_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11909_12 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1RD_0LB---_0RA0LF_0RG1RE_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11909_13 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1RD_0LB---_0RA0LG_0RG0LA_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11909_14 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE1RD_0LB---_0RA0LG_0RG0LB_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
