(* RRBA7_168.v — 5 machine-checked BB(7) RRBA proofs (shard 168) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_168_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LG0LD_0LE1LC_1LF0RC_1RA1RF_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_168_01 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1RD_0LE0LA_0LF0RA_1LB---_1RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_168_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0LD_1LA1LF_1RB0RG_0RC1LB_1LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_168_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD1LC_1LG1LA_1RA0LD_1LD0RA_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_168_04 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE0LC_1RA1LB_0LG0RD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
