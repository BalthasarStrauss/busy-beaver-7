(* RRBA7_760.v — 5 machine-checked BB(7) RRBA proofs (shard 760) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_760_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE0RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_760_01 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD1RC_0RE---_1LE1LF_1LA0LF_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_760_02 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RA_1LE1RG_0LF0LE_1RF0RD_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_760_03 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LF1LD_1LE0LC_1RF0LG_1RA1LB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_760_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE1RF_1RA0RB_0LF1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
