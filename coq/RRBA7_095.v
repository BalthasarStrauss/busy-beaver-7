(* RRBA7_095.v — 5 machine-checked BB(7) RRBA proofs (shard 95) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_095_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RB_1LE0RC_1LD1LA_1LG1LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_095_01 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1LA_0RC1LC_1RC1RE_0LG0LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_095_02 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LD1RD_0RC1RE_1RA1LF_---1LG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_095_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD1LD_1RF1LE_0LG1LC_0RB1LF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_095_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_0LE---_1LF1LF_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
