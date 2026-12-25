(* RRBA7_1141.v — 5 machine-checked BB(7) RRBA proofs (shard 1141) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1141_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1141_01 : ~halts (TM_from_str "1RB1RE_0LC0RE_0RE0RD_1LB---_1LF1RG_1RA0LF_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1141_02 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF1RG_1RF0RC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1141_03 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD1RE_1LE1RD_0RF0LE_0LG---_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1141_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LD0LE_1LF1LG_1RA---_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
