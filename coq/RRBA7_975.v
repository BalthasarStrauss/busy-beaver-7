(* RRBA7_975.v — 5 machine-checked BB(7) RRBA proofs (shard 975) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_975_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE1RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_975_01 : ~halts (TM_from_str "1RB0LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_975_02 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RB_0LE0LF_1RA0LD_1RE1RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_975_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LC_1LC1RE_1LF0RD_1RA0LF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_975_04 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD1RA_0LE0LD_1RF0RB_1RE1LC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
