(* RRBA7_897.v — 5 machine-checked BB(7) RRBA proofs (shard 897) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_897_00 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RB_1RE0RE_1LF0LC_1LA1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_897_01 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1LB_1LE0RB_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_897_02 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RA1RD_1LE---_0LC0LF_0LD0RF_0RB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_897_03 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD0RG_1LA---_0LG0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_897_04 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LF1RD_1RE1LD_1RC1RA_1LG0LF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
