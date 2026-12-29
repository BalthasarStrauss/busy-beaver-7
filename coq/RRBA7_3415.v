(* RRBA7_3415.v — 5 machine-checked BB(7) RRBA proofs (shard 3415) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3415_00 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LC_0LE1LG_1LA0RF_1RB1LA_0LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3415_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0LE_1RF0LC_1LB1RC_1RG1RA_0RE0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3415_02 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LE1LA_1RE0RG_0LF---_0RF0RC_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3415_03 : ~halts (TM_from_str "1RB0LA_1RC0RE_1RD---_1RE1LA_1LF1RG_0LB0RD_1RC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3415_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LE1LD_1LA0RG_1RF0LD_0RB0RE_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
