(* SBC7_5709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_01 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_02 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_03 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_07 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_08 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_09 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_10 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_0RG0RA_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_11 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_1RG0RA_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_12 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_1RG0RA_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_1RG0RA_0LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5709_14 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD---_0LE1RF_0LB1LE_1RG0RA_0LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
