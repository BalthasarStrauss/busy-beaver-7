(* RRBA7_2988.v — 5 machine-checked BB(7) RRBA proofs (shard 2988) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2988_00 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0RB_0LE1LD_0LF0LG_0RA1LE_0LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2988_01 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_0RB0LE_1LF0RE_0LA0LG_0LD1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2988_02 : ~halts (TM_from_str "1RB0LA_0RC---_0LD1RF_1LE1RE_1RD0LA_0RG1LD_0RC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2988_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LG_1RB1LF_1RA---_0RE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2988_04 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_1LE---_1LA0LE_1LG1RA_0RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
