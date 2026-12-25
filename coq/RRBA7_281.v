(* RRBA7_281.v — 5 machine-checked BB(7) RRBA proofs (shard 281) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_281_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_1LE0LG_0RA---_1RA1LA_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_281_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_0LE0LA_1LF0RG_1RB0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_281_02 : ~halts (TM_from_str "1RB1LB_1LA1RC_1RF1LD_0RE0LE_1LE1LA_0RE1RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_281_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0LG0LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_281_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0RG_1RE1LD_1RF0RA_---1RE_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
