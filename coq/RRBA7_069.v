(* RRBA7_069.v — 5 machine-checked BB(7) RRBA proofs (shard 69) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_069_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RE_0RB1LA_1LF1RG_1LA---_0RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_069_01 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RE_0RF1RE_0LF---_1RG1LA_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_069_02 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1LD1RF_---0RB_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_069_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RE_1LC1LA_1LG0RF_1RG---_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_069_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1RF1LD_---0RB_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
