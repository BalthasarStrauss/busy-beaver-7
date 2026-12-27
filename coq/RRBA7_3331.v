(* RRBA7_3331.v — 5 machine-checked BB(7) RRBA proofs (shard 3331) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3331_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RF_1LA0RF_1RA0LB_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3331_01 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1LC_0RA0LF_0LC1RG_1LD0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3331_02 : ~halts (TM_from_str "1RB---_1LC0LD_1LA0LD_1LB0RE_1RD1RF_1RG0RD_1LF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3331_03 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE1LD_1LB1LD_0LA1LF_0RC1RA_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3331_04 : ~halts (TM_from_str "1RB1RE_0RC1LA_1RD0RA_0LA1LE_1LF1RG_---0LD_1RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
