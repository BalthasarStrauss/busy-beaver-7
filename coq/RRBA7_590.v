(* RRBA7_590.v — 5 machine-checked BB(7) RRBA proofs (shard 590) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_590_00 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RC_0LE0LD_1RE0RB_1RG1RE_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_590_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD1LD_1LE1RF_0LB0LG_0RA0LF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_590_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_1LF1LE_0LG1LA_1RC0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_590_03 : ~halts (TM_from_str "1RB0RD_1RC0RF_1RD1RA_1LE1RC_---0LF_1LA1RG_0LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_590_04 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RG_1LE0RC_0LE0LF_1RA1RD_0RF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
