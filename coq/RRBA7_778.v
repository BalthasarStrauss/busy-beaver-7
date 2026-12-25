(* RRBA7_778.v — 5 machine-checked BB(7) RRBA proofs (shard 778) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_778_00 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RA_0LE0LD_1LA1LF_0LE1LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_778_01 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF1LD_0LE---_1RA1LE_1LC0RG_0RG0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_778_02 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0LG_1LF1LE_1LF0LD_1RG0LB_0LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_778_03 : ~halts (TM_from_str "1RB0RE_1RC---_1LC0LD_1RA1LD_1RF1RE_1LG0RF_0LC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_778_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LF0LD_0LE---_0LC1RG_1RG0RG_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
