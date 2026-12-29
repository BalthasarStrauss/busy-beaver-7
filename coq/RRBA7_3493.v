(* RRBA7_3493.v — 5 machine-checked BB(7) RRBA proofs (shard 3493) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3493_00 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA1RA_1RE0LE_1RF0LA_1RG0LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3493_01 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD0LC_1RE0RB_1LA1LF_0LA0LE_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3493_02 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD---_1RF0RE_1LF1LD_1RG0LB_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3493_03 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1RE1LE_1LD1RF_0RA0LG_1LA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3493_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LC0RD_0LD1RE_0LA---_0RG0RB_1LD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
