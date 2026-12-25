(* RRBA7_147.v — 5 machine-checked BB(7) RRBA proofs (shard 147) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_147_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0RA_1RE1LD_1RF0RA_---1RE_0RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_147_01 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RA_0LE0LD_1RE0RC_1RG0RC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_147_02 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0LC_0RD1RE_1RF1LC_0LE0RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_147_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_0RE0RF_1RA1LB_0RB0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_147_04 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RC_1LA1LE_1LF0LD_1RE0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
