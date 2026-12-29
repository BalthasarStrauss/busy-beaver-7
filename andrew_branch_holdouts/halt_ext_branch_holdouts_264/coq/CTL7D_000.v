(* CTL7D_000.v — 4 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 0) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG mir=False *)
Lemma ctld_000_00 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD0LG_1LE1RF_1LA0LE_0RA1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_000_01 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD1LB_1LA1LF_---1RA_0LG1RD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_000_02 : ~halts (TM_from_str "1RB0RB_1RC0RF_0LD1LC_0RE0LC_1RA0LF_0RG0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_000_03 : ~halts (TM_from_str "1RB0RB_1RC0RF_0LD1LC_0RE0LC_1RA1RD_0RG0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.
