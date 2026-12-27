(* RRBA7_2982.v — 5 machine-checked BB(7) RRBA proofs (shard 2982) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2982_00 : ~halts (TM_from_str "1RB0LD_0RC0RB_0RD0RA_1LE1RA_0LF---_1LG0LC_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2982_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RF_1LE1RE_1RD0LA_0RB0LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2982_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LA0RA_1RF0LB_0RD---_0LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2982_03 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1RC_1LE0RF_1LA0LE_1LE0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2982_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB0LD_1LE---_1LF1LC_0RG0LE_0RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
