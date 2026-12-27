(* RRBA7_2414.v — 5 machine-checked BB(7) RRBA proofs (shard 2414) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2414_00 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD0LF_1RE1RA_1LF---_1LB1LE_0LE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2414_01 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1LA1LA_0RA1LF_0LG---_0LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2414_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0RA_1RE1LD_1RF0RA_---1RE_0RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2414_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_---0LD_1LE1LC_1LA0RC_0RG1LG_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2414_04 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RA_1LE1LD_0RB0LF_0LD1LG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
