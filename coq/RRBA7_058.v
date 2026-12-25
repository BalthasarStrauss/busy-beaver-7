(* RRBA7_058.v — 5 machine-checked BB(7) RRBA proofs (shard 58) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_058_00 : ~halts (TM_from_str "1RB0LD_0LB0RC_0RD1RC_1LE1LF_1RD0RG_1LD1LA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_058_01 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA0RD_0RB1RC_1LC1RF_1LB1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_058_02 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LA_1LE0LB_1RF0LC_1RA1RG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_058_03 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE1RB_1LG1LF_0LA---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_058_04 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LC_1LA0LG_1RF1RB_1LC0LB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
