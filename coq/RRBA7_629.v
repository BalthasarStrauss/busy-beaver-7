(* RRBA7_629.v — 5 machine-checked BB(7) RRBA proofs (shard 629) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_629_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RF_0LE1RB_1LF0RB_---0LG_0LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_629_01 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA1RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_629_02 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_0LE0RG_1LF1RE_1RA0LG_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_629_03 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RD0LC_1LE1RF_1RB1LE_0RB1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_629_04 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD1RA_1RE0LD_1LB---_0RG1RA_0LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
