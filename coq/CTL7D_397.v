(* CTL7D_397.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 397) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_00 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RG_1LE0LD_1LF1RE_1LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LG_1RE0RD_1RF1LE_1RA0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LG_1RE1LA_---1RF_1LA0LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RG_1LE1RA_---1LF_1RA0RG_0RD1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_1LE0LD_0LF1RE_1LA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LF_1RE0RD_0RF1LE_1RA1LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG0LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_04 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RG_1LE0LD_0LF1RE_1LA1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LG_1RE0RD_0RF1LE_1RA1LC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD---_1RE0RE_1LF0LE_1LA1LG_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD---_1LE0LE_1RF0RE_1RA1RG_1LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_06 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RA_1LD0LE_0LF1LF_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LA_1RD0RE_0RF1RF_1RA0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RA_1LD0LE_0LF1LF_1LA1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LA_1RD0RE_0RF1RF_1RA1RG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_08 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LA_1LE0LA_1RF1LE_0LC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RA_1RE0RA_1LF1RE_0RC0RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_397_09 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LA_1RE1LA_1LC0RG_0LD1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RA_1LE1RA_1RC0LG_0RD1RD_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_397_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LA_1RE1LA_1LC1RG_0LD1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RA_1LE1RA_1RC1LG_0RD1RD_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LG_1LD0LE_0LF1LF_1LA1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RG_1RD0RE_0RF1RF_1RA1RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RG_1LD0LE_0LF1LF_1LA1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1LG_1RD0RE_0RF1RF_1RA1RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RG_1LE0RA_1LA0LE_0LE0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1LG_1RE0LA_1RA0RE_0RE0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RG_1RE0LG_1LF---_1LA0LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1LG_1LE0RG_1RF---_1RA0RG_0RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_15 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_0LE---_0LA1LE_1RD1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_0RE---_0RA1RE_1LD1RG_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_16 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE1LC_1RC0RF_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE1RC_1LC0LF_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_17 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1RE---_0LA1LE_1LE1LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1LE---_0RA1RE_1RE1RG_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_18 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD1LA_1LD1RE_---1LC_1LG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_0LD1RA_1RD1LE_---1RC_1RG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_19 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LB1RD_1RE1LD_1LA0RG_0LA1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1RB1LD_1LE1RD_1RA0LG_0RA1RE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_397_20 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RE_0LE0LG_1RF1LE_---1RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LE_0RE0RG_1LF1RE_---1LC_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_397_21 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RE_1LE0LG_1RF1LE_---1RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LE_1RE0RG_1LF1RE_---1LC_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_397_22 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RE_1RE0LG_1RF1LE_---1RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LE_1LE0RG_1LF1RE_---1LC_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_23 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD0RG_0RE1RA_1LE1LA_1LE0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD0LG_0LE1LA_1RE1RA_1RE0RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_397_24 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD1RD_1RE0LG_0LA0RA_1LA1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD1LD_1LE0RG_0RA0LA_1RA1RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
