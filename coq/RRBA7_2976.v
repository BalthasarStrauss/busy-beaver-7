(* RRBA7_2976.v — 5 machine-checked BB(7) RRBA proofs (shard 2976) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2976_00 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LG1RE_0RF0LD_1LD1RA_1RF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2976_01 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_0LG1RE_0RF0LD_1LD1RA_1RC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2976_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RG_1RA1LE_0RE1LD_0LE1LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2976_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RB_0RB0LE_1LA1LB_0LD0RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2976_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1RE0LE_0RA0RA_0RC1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
