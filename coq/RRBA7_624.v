(* RRBA7_624.v — 5 machine-checked BB(7) RRBA proofs (shard 624) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_624_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA0RG_1RA0RC_0LB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_624_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA1LF_0LG0RC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_624_02 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LE1LD_1LB---_0RA1LF_1LA0LG_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_624_03 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RB_1LE0LG_0LA1LC_1LF1LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_624_04 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LA1LD_1RE0LF_1RG0RD_0LB---_0RB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
