(* RRBA7_2417.v — 5 machine-checked BB(7) RRBA proofs (shard 2417) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2417_00 : ~halts (TM_from_str "1RB---_0LC1RG_0LD1LC_0LE0RE_1LF0RB_0LG0RB_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2417_01 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_1LE0LD_1RF1LD_1RA0RF_0LG0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2417_02 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1RG_1LA1LC_0RF---_1RD1LA_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2417_03 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LD0LB_1RE0LE_0RA0RA_0RE---_0RC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2417_04 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RB---_1LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
