(* RRBA7_3329.v — 5 machine-checked BB(7) RRBA proofs (shard 3329) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3329_00 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RF_0LD0LE_1LA1RB_0RG1RD_0RC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3329_01 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD---_0LG0LE_1LD1LF_1RB0RG_1RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3329_02 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RE_0LE0LG_1RA1LF_0LD0RB_1RE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3329_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RE_1LE1LF_1RB0LF_1LA1LG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3329_04 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RA1RD_1LE---_1RA0LF_1LG1LE_0LC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
