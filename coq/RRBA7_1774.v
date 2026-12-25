(* RRBA7_1774.v — 5 machine-checked BB(7) RRBA proofs (shard 1774) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1774_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE1RF_1RD1LE_1RA0RB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1774_01 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LA1LD_0LE1LF_0RB---_1RG0LC_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1774_02 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1774_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA1RF_1RB0RB_0RA1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1774_04 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LA0LB_1RF1RC_1RC0RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
