(* RRBA7_2979.v — 5 machine-checked BB(7) RRBA proofs (shard 2979) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2979_00 : ~halts (TM_from_str "1RB1RC_1LA---_1RG0LD_0LE1LD_1RF1LF_0RA1LF_1RE0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2979_01 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_0LE0LD_0RC0LE_0RG1RA_1LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2979_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1RA_1LE---_0LA0LF_0LD0RF_0RC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2979_03 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LC_0RA0RC_1RF0RG_0LC1RA_0RE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2979_04 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1LC_0RA0LF_0LC1RG_1LD0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
