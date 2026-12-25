(* RRBA7_926.v — 5 machine-checked BB(7) RRBA proofs (shard 926) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_926_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LF1LE_1LG1LA_1RB0RB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_926_01 : ~halts (TM_from_str "1RB1LA_0LC0RD_0LD1RD_1RE0LA_1RF0RB_1LD0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_926_02 : ~halts (TM_from_str "1RB1RE_0RC1RB_1RD0LF_0LA1RF_1LE1LD_0RG0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_926_03 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD1RA_1RE0LD_1LB---_0RG1RA_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_926_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_1RE0LD_1LF1LG_1RA1LB_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
