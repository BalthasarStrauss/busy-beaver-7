(* CTL7D_6251.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6251) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6251_00 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LB1LD_0RD1RA_1LB0RE_---1LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0RB1RD_0LD1LA_1RB0LE_---1RG_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6251_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0RC0LF_0RF1RG_1RC1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LA0RD_0LC0RF_0LF1LG_1LC1RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6251_02 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1LG_0RE1LB_1RA1RG_---0RE_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD1RG_0LE1RB_1LA1LG_---0LE_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6251_03 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC1RD_1RA1RE_0LA---_0RG0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC1LD_1LA1LE_0RA---_0LG0LF_1RG1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6251_04 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LA1RD_0LD1RE_0RF0RE_1LD1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1RA1LD_0RD1LE_0LF0LE_1RD1RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6251_05 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD1RC_0RB1LE_0LD0RA_1LC0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD1LC_0LB1RE_0RD0LA_1RC0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6251_06 : ~halts (TM_from_str "1RB1RG_1LB0LC_1LD0LG_0RE---_1RA0RF_1RE0LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1RD0RG_0LE---_1LA0LF_1LE0RD_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6251_07 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD1RA_1LD1LE_1LB1RF_---0LD_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0LD1LA_1RD1RE_1RB1LF_---0RD_0LE0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
