(* SBC7_5021.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5021) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5021_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RA1RF_0RG0RA_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5021_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RA1RF_1RG0RA_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5021_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RA1RF_1RG0RA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5021_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RA1RG_0RG0RA_0LB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5021_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RA1RG_0RG0RA_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5021_05 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RA1RG_0RG0RA_0LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5021_06 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RE1RF_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5021_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RE1RF_0RG0RA_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5021_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_---1RD_0LE1LD_1RE1RF_1RG0RA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5021_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RA_1LE0LA_1RC0LD_0RC1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5021_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RA_1LE0LA_1RC0RG_0RC1RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5021_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RA_1LE0LA_1RC1RD_0RC1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5021_12 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RA_1LE0LA_1RC1RG_0RC1RE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5021_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RA_1RE0LE_0RB0LC_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5021_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RA_1RE0LE_0RB0LC_0RG---_1RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
