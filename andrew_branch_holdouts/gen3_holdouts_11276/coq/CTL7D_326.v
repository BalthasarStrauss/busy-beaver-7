(* CTL7D_326.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 326) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG mir=False *)
Lemma ctld_326_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_326_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_326_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.
