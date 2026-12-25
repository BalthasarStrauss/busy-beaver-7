(* RRBA7_154.v — 5 machine-checked BB(7) RRBA proofs (shard 154) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_154_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LE---_0LB1LG_1RE0LB_0LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_154_01 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD1RA_1LE0LA_0LB1LB_1RC1RG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_154_02 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LF1LD_0LE0LC_1RA1LG_1RE---_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_154_03 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RF_0LA0RB_0LC0LB_0RD1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_154_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1LA_1RA0LG_0RD---_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
