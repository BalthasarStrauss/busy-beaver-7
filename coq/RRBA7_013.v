(* RRBA7_013.v — 5 machine-checked BB(7) RRBA proofs (shard 13) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_013_00 : ~halts (TM_from_str "1RB---_0RC0RF_1LB1LD_1LE1LC_0RG1RF_1RE0LC_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_013_01 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1RE0RA_1LE0LF_0RD0LG_1LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_013_02 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RE_1LC1RG_0RA1LF_0LG0RE_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_013_03 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RB_0LE0LF_0LD0LF_1RA1RC_1RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_013_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE0RA_1RF0LE_0LG---_0RD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
