(* RRBA7_067.v — 5 machine-checked BB(7) RRBA proofs (shard 67) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_067_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1RD0RF_1LE0RA_1LA1LE_1RG1LF_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_067_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1LA_1LF1LC_0RD1RE_1LA0RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_067_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD---_1LE0RA_1LA1LE_1RD1RG_1LG0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_067_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1LB_0LE1LB_1LF---_0LA1LG_0RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_067_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RC_0LF1RE_1LB0RC_---1LG_0LA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
