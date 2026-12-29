(* RRBA7_3510.v — 5 machine-checked BB(7) RRBA proofs (shard 3510) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3510_00 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RE0LD_1LE---_1LF0LG_1RB1LE_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3510_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RE0LD_1LE---_1LF0LG_1RA1LE_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3510_02 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA1LD_1LC0LC_0RA1LF_---0LA_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3510_03 : ~halts (TM_from_str "1RB0RB_1RC1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3510_04 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LB_0RA1LE_1LF0LG_1LA1LD_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
