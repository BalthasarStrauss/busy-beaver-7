(* RRBA7_963.v — 5 machine-checked BB(7) RRBA proofs (shard 963) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_963_00 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD1RF_1LB0LF_0LB---_0RF0RG_1LD1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_963_01 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LD0LC_0LE0LA_1LF0RG_1RG---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_963_02 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_1LG0LE_1LA1LF_0LC---_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_963_03 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LE0LD_0RB0LF_1LF1RA_1LG---_1RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_963_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1RE0LE_0RA1LG_0RC1RE_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
