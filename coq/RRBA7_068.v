(* RRBA7_068.v — 5 machine-checked BB(7) RRBA proofs (shard 68) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_068_00 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_1LB0LE_1RC1LG_1RC0RE_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_068_01 : ~halts (TM_from_str "1RB0LD_1RC1LD_0LB1RE_0LA0RC_1RF---_0RG0LA_1LD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_068_02 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD1RC_1RE1LA_1LB0RE_1LE1LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_068_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RE_0RE1LA_1LF0RB_0RC1LG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_068_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_0RA1LE_1LF1LD_0LG1RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
