(* RRBA7_082.v — 5 machine-checked BB(7) RRBA proofs (shard 82) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_082_00 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RC_1LE1RD_0LB1LA_---1LG_0LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_082_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LC_1LA1RB_0RD1LF_0LG0LF_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_082_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD1RF_1LA1LC_1LD1RD_---0RG_1LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_082_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD1RF_1LA1RG_1LD1RD_---1LE_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_082_04 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RD_1RG1LA_0LB0LF_0RD0LC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
