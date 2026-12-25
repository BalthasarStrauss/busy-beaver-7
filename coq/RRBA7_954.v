(* RRBA7_954.v — 5 machine-checked BB(7) RRBA proofs (shard 954) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_954_00 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RC_1LG0LE_0LA0LF_1RG1LA_0RE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_954_01 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RA_0LE1LB_1LG1RF_1RE1RE_0RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_954_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_1LE---_1LA0LG_1RB0RF_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_954_03 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LE1RD_1LE---_1RE1LF_0RG1RA_1RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_954_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1RF---_0RG0RD_1RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
