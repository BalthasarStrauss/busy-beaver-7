(* RRBA7_3481.v — 5 machine-checked BB(7) RRBA proofs (shard 3481) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3481_00 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0RE_1RE0LD_1LF---_1RG1LF_0LD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3481_01 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD0RA_1LE0LF_1RB0RF_0LG0LC_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3481_02 : ~halts (TM_from_str "1RB1RB_1LC---_1LE0RD_0RF1RC_0LD0LC_1RA0RG_1RC1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3481_03 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RE_1LB0LD_1RA0RC_1LG0LE_0RC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3481_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RA_0RF---_1LC0RB_1RD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
