(* RRBA7_142.v — 5 machine-checked BB(7) RRBA proofs (shard 142) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_142_00 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RB_0LE0LF_1RA0LD_1RE1RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_142_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_---1LD_1RE0LG_0RG1RF_1RD0LA_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_142_02 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_142_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RC_1LF1LE_0LG0LD_1LA0LB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_142_04 : ~halts (TM_from_str "1RB0RC_1RC1LB_0RD1RE_1LB0RF_1LF1RA_0RG0LF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
