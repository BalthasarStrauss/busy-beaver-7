(* RRBA7_192.v — 5 machine-checked BB(7) RRBA proofs (shard 192) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_192_00 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LG_1LF---_0LC0LE_1RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_192_01 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LC0LD_1LE1LD_1LF1LF_1LG---_1RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_192_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_0RB0LG_0LA1RA_1RA---_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_192_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_0RE0RF_1RA1RC_0RB1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_192_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LD0LC_0LE0LG_1LF0RG_1RG---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
