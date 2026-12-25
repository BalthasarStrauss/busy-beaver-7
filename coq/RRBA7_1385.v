(* RRBA7_1385.v — 5 machine-checked BB(7) RRBA proofs (shard 1385) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1385_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_1LF1LE_1LD1LA_1RC0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1385_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RD0RB_1RF1RA_0RG0LC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1385_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1RD0LE_1LA1RF_0LF---_1RC0RG_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1385_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_1RD1LA_1LE1RD_1LA1LF_1LG0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1385_04 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_1RE0LD_0LF0RA_1RA1LF_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
