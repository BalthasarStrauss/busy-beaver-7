(* SBC7_5711.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5711) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LE_1LC1RB_0LB1LE_1RG0RA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5711_01 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LG_0LE1RF_0LB1LE_0RC0RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5711_02 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LG_0LE1RF_0LB1LE_0RC0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5711_03 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LG_0LE1RF_0LB1LE_0RC0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5711_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LG_0RE1RB_1LF---_0LD0RA_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LG_1LE1RB_---0LB_0LD0RA_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5711_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LG_1LE1RF_0LB1LE_0RC0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_07 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0RE_0LE1RB_0LB1LE_0RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_08 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0RE_0LE1RB_0LB1LE_1RG0RA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_09 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0RE_1LC1RB_0LB1LE_1RG0RA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_10 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0RG_0LE1RB_0LB1LE_0RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_11 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD1LE_0LC1RB_0LB1LC_0RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_12 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD1LE_0LC1RB_0LB1LC_1RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD1LE_0LC1RB_0LB1LE_0RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5711_14 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD1LE_0LC1RB_0LB1LE_1RG0RA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
