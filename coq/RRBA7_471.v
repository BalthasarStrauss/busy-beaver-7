(* RRBA7_471.v — 5 machine-checked BB(7) RRBA proofs (shard 471) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_471_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LD0LC_0RE0RB_1LF0RG_1RA1LA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_471_01 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_0LE1RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_471_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_0LG1LA_1RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_471_03 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_0LE0LD_1RF0RC_1RG---_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_471_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RG_1LE1RB_1LF0RE_1LC1LE_1LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
