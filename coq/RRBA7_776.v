(* RRBA7_776.v — 5 machine-checked BB(7) RRBA proofs (shard 776) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_776_00 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0RG_1LE0RB_1LA0LF_0RC0LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_776_01 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE1RC_1LA1LF_0LG1RC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_776_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_1LF1LA_0RA0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_776_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0RF_0LD0LE_1RB1LE_0RC1RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_776_04 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
