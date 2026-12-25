(* RRBA7_015.v — 5 machine-checked BB(7) RRBA proofs (shard 15) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_015_00 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0RE_1RC0LF_1LB1RC_0LG---_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_015_01 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RG1LB_1LB1RF_1RC0RE_1RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_015_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_1LG1LB_1LB1RF_1RG0RE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_015_03 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0RC_1LE0LF_1LG1LF_0RB1RA_0LB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_015_04 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0RC_1LB1RB_1LF1RB_1LG---_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
