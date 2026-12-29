(* SBC7_6836.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6836) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_00 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LE_1LE1RF_0LB1RG_0RA1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6836_01 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LF_1LE1RD_0LB1RA_0LB---_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_02 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LD_1LE1RF_0LB1RE_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_03 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LD_1LE1RF_0LB1RE_0RA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_04 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LE_1LB1RF_1RF0LB_0RA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_05 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LE_1LE1RB_0LB0RF_0RA1LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6836_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LE_1LE1RB_0LF0RA_1RG0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_07 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LE_1LE1RF_0LB0LF_0RA0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LE_1LE1RF_0LB0RA_1RC0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LE_1LE1RF_0LB0RA_1RC0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_10 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LE_1LE1RF_0LB0RA_1RC0RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_11 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LE_1LE1RF_0LB0RA_1RC1RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_12 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LE_1LE1RF_0LB1LA_0RA---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6836_13 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1LE0LF_0LB0RC_0RA0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6836_14 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1LE1RB_0LB---_0LB0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
