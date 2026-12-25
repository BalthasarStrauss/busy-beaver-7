(* RRBA7_1965.v — 5 machine-checked BB(7) RRBA proofs (shard 1965) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1965_00 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1RE_1LC0RD_1RF0RC_1LA0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1965_01 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RD0LC_1LE0RF_1LF1LA_0LE0RD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1965_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LF0LD_1LE1LC_1RA0LB_0LG0RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1965_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RG_1LE1RA_1LC0LF_1RE0LE_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1965_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1LE1RF_1LF0LE_1RG0RA_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
