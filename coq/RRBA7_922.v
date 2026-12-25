(* RRBA7_922.v — 5 machine-checked BB(7) RRBA proofs (shard 922) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_922_00 : ~halts (TM_from_str "1RB1RF_1LB1LC_1RD1RG_1RE1LD_1LG1RF_1RC0RA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_922_01 : ~halts (TM_from_str "1RB1RG_1RC1LC_1RD0LC_1LB0RE_1RF1RF_1RA0RD_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_922_02 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD---_1RF1LE_0RE0LC_1RB0RA_0RF1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_922_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_0RD1RD_1LE0RC_0LE0LF_1RG1RC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_922_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LC1RD_1RC0LE_1LC1LF_0LG1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
