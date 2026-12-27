(* RRBA7_3337.v — 5 machine-checked BB(7) RRBA proofs (shard 3337) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3337_00 : ~halts (TM_from_str "1RB1RC_1RC1LA_1RD0RA_0LE1LG_1LF1LE_0RB0LD_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3337_01 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0LG_0LG0RA_1LA0RE_0LC0LB_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3337_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1RF---_1RG0RD_1LF1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3337_03 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LC0LD_1LE1LD_1LF0RB_1LA0LA_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3337_04 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0RE_0LC1LC_1LF1RG_1LA0LD_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
