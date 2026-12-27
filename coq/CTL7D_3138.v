(* CTL7D_3138.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3138) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3138_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0LA_1LB0LE_0RC1LF_1RB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0RA_1RB0RE_0LC1RF_1LB0RD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3138_01 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RG_1LF0LE_---1LC_0LA1LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LG_1RF0RE_---1RC_0RA1RF_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3138_02 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD---_0LE0LG_1LF0LB_1RA0LD_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_0LD---_0RE0RG_1RF0RB_1LA0RD_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3138_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD---_1LA0LE_1LE1LD_0RA1RG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD---_1RA0RE_1RE1RD_0LA1LG_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3138_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RE_1LE0LD_0LF1LE_1RA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LE_1RE0RD_0RF1RE_1LA0RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3138_05 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD1RA_0LE0LD_1LF1LE_1RA---_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD1LA_0RE0RD_1RF1RE_1LA---_0LF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3138_06 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD1RD_1LA0LD_0LF0LE_1RF0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_0LD1LD_1RA0RD_0RF0RE_1LF0LA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3138_07 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_0RB0LE_1LD0LE_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_0LB0RE_1RD0RE_1LG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
