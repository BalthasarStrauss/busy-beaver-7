(* RRBA7_006.v — 5 machine-checked BB(7) RRBA proofs (shard 6) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_006_00 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RF_1LG0LF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_006_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LF1RC_1RF1RG_1LA0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_006_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1RA_0RA1LB_0RA1RF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_006_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1LG_0LD0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_006_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RF0RC_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
