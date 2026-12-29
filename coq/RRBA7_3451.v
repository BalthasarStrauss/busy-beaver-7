(* RRBA7_3451.v — 5 machine-checked BB(7) RRBA proofs (shard 3451) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3451_00 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0LB_1LE1LG_1RF1LA_1RA0RE_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3451_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LG1LA_---1RE_0RF0RE_1LG0LC_1LB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3451_02 : ~halts (TM_from_str "1RB1RG_1RC0LA_0LD0LE_0LE1LE_0RF1LC_1LA0RB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3451_03 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LC0LD_1LE1LD_1LF0RB_1LA0LA_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3451_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA---_0LF1LC_0RC1LG_0RC1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
