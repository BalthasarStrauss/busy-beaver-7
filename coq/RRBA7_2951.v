(* RRBA7_2951.v — 5 machine-checked BB(7) RRBA proofs (shard 2951) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2951_00 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LA1RD_0RA1RE_0RC---_0LD1LG_1RF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2951_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LD_---0RF_1LB1RG_0RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2951_02 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_0RD0RB_1RF0LG_0RA---_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2951_03 : ~halts (TM_from_str "1RB---_1LC1RB_0RB0LD_1LE1RC_1LF0LG_1LA1LD_0LC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2951_04 : ~halts (TM_from_str "1RB0LC_0LA1RE_1RD1LC_0RB1LA_0RF1RA_1RG0RD_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
