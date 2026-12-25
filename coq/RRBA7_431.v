(* RRBA7_431.v — 5 machine-checked BB(7) RRBA proofs (shard 431) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_431_00 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LC_1LA1RG_0RB1LA_0RB0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_431_01 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RC_0LA1LE_1LD1LF_1RB0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_431_02 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LD1LC_1LE0RA_1LF0LF_1RA1LG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_431_03 : ~halts (TM_from_str "1RB1LC_0RC1RA_0LD1LE_1LB0LC_0RF1LG_0RA0LE_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_431_04 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF0LD_0RE1LF_1LA1RE_1LE---_1LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
