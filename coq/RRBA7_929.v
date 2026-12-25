(* RRBA7_929.v — 5 machine-checked BB(7) RRBA proofs (shard 929) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_929_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_1LE0LA_1RA0LB_0RD1LG_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_929_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RD0LD_1RA1LB_0LF0LG_0RD---_1LE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_929_02 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RB_1LE0RC_0LF0RA_0RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_929_03 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1RD0RB_0RF1LD_1RA1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_929_04 : ~halts (TM_from_str "1RB1RE_1RC0RD_0LD1LC_0RA1LC_0RA1RF_1RG1RA_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
