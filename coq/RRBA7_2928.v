(* RRBA7_2928.v — 5 machine-checked BB(7) RRBA proofs (shard 2928) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2928_00 : ~halts (TM_from_str "1RB1LE_1LC1LD_0LG0LD_1RA0LB_1RF1RE_1RD1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2928_01 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RC0LD_0RE1RF_1LF1RA_1LG---_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2928_02 : ~halts (TM_from_str "1RB1RE_1LC0RB_0RA0LD_1LA0LC_0RG0RF_1LG---_0LC0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2928_03 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RE_0LE0LG_1RA1LF_0LD0LB_1RE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2928_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_0LE0RF_1RB1LF_0LG0LA_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
