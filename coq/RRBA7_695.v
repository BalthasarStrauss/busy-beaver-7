(* RRBA7_695.v — 5 machine-checked BB(7) RRBA proofs (shard 695) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_695_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LC_1RE0RB_1RD0RA_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_695_01 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_695_02 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA1RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_695_03 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LD0LB_1RE0LC_0RF1RG_0RA1RF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_695_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LB_1RE0LG_1LF0LF_0RB1LA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
