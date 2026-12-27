(* RRBA7_3347.v — 5 machine-checked BB(7) RRBA proofs (shard 3347) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3347_00 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE0RD_0LB1RF_0RD1RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3347_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1RB_0RF1LE_0LA0LG_1RA0RA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3347_02 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1LE1LG_1RF1LC_1RB0RF_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3347_03 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_1LE1RG_0LA1LF_1LB---_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3347_04 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE0LD_1LA0LD_0RA0RF_0RG---_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
