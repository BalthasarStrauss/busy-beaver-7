(* SBC7_1801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_00 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA---_0RG0RE_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_01 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA---_0RG1RB_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_02 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA---_0RG1RC_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_03 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RC_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_04 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RC_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_05 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RC_0RE1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_06 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RC_0RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_07 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RC_0RE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_08 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RC_0RE1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_09 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RG_0RE1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_10 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RG_0RE1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_11 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1801_12 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA0RG_1RC0RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1801_13 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA0RG_0RA1RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1801_14 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA0RG_0RF1RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
