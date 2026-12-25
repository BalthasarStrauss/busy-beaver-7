(* RRBA7_100.v — 5 machine-checked BB(7) RRBA proofs (shard 100) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_100_00 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LA_0LD1RE_0RF---_1LA1RA_1LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_100_01 : ~halts (TM_from_str "1RB0LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_0RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_100_02 : ~halts (TM_from_str "1RB0LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA0RD_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_100_03 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LD_0RD0RE_1LF1RF_0LB0LF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_100_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RG1RD_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
