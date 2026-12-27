(* RRBA7_2937.v — 5 machine-checked BB(7) RRBA proofs (shard 2937) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2937_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LD0LB_0RE1RB_1RF0RA_1LE1RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2937_01 : ~halts (TM_from_str "1RB1RA_1LC---_1RD0LC_0RE1RG_1LB1RF_0RE0RF_1RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2937_02 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LG1LD_0LE0RA_1LA1LB_0RA0LC_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2937_03 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_1RC1LF_1RD0LG_1LD0RE_1LF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2937_04 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0RG_1RF0RD_1LA1RB_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
