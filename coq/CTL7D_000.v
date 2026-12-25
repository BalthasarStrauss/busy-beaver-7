(* CTL7D_000.v — 5 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 0) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod mir=False *)
Lemma ctld_000_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1LC_---0LE_1LA1LE_1RA0RG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod 2001 8000 4000 4 3200 2 4 12 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod mir=False *)
Lemma ctld_000_01 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD1LB_1RA1RE_0RD0RF_1RD0RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod 2001 8000 4000 1 3200 3 6 4 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod mir=False *)
Lemma ctld_000_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD0RB_1LA---_0RF1LG_1LG1RA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod 2001 8000 4000 3 3200 3 6 4 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU mir=False *)
Lemma ctld_000_03 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0LC_1RE1LA_1RF0RC_0LG1LF_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU 1001 2000 1500 6 1600 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod mir=False *)
Lemma ctld_000_04 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RE1LD_1RE0LD_1RA0RC_0RG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod 2001 8000 4000 1 3200 2 4 12 0)). vm_cast_no_check (eq_refl true). Qed.
