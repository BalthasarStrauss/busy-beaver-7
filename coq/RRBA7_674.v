(* RRBA7_674.v — 5 machine-checked BB(7) RRBA proofs (shard 674) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_674_00 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LB1RD_1RE0RD_0LE1LC_0LA1LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_674_01 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LD0RG_0LF0LE_0LC1RC_1RG1RF_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_674_02 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LD1LC_1RE0LG_0RA0RE_0RG---_1RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_674_03 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RB_1LA0LF_1RB0LD_0RB1LG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_674_04 : ~halts (TM_from_str "1RB1LA_1LC0LD_0RA0LD_1LE1RC_0LB0LF_0LC1LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
