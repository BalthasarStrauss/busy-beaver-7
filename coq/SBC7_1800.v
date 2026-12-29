(* SBC7_1800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_00 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RG_0RE1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_01 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RG_0RE1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_02 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_03 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LD_1LE1RF_0LA0RC_0RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_04 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LD_1LE1RF_0LA1LF_0RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_05 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LE_1LE1RF_0LA---_0RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_06 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RC_0RE1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_07 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RC_0RE1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_08 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RC_0RE1RC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_09 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RC_0RE1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_10 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RC_0RE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_11 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RG_0RE1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_12 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RG_0RE1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_13 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1800_14 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0RG_1LE1RF_0LA0RC_0RE1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
