(* RRBA7_3348.v — 5 machine-checked BB(7) RRBA proofs (shard 3348) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3348_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RD_1LF0LE_1LD0RG_0LA1RD_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3348_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RA_0RB1LE_0LF0LG_0RA---_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3348_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RF_1LE1RE_1RD0LA_0RB1LD_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3348_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RB_0LE0RG_1LA1LD_1LE0RB_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3348_04 : ~halts (TM_from_str "1RB0LF_1LC0LA_1LA1LD_1RE0RD_1LF1RC_1RG0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
