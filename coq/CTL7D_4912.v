(* CTL7D_4912.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4912) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LD0LC_1RE0LA_0RG1RF_1RE---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RD0RC_1LE0RA_0LG1LF_1LE---_1LB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_01 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA1RD_1LD0LB_0LF1LC_1RD0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_1LA1LD_1RD0RB_0RF1RC_1LD0RG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_02 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RG1RD_---0LB_0LF1LF_1RG0LC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_1LG1LD_---0RB_0RF1RF_1LG0RC_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_03 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LC_1RE0LA_1LF1RD_1LE1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RD0RC_1LE0RA_1RF1LD_1RE1LG_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_04 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LC_1RE0RB_1LF1RD_0LA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RD0RC_1LE0LB_1RF1LD_0RA1LG_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_05 : ~halts (TM_from_str "1RB0RA_1LC1LG_---0LD_1LE0LD_1RF0RB_1LB1RE_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_---0RD_1RE0RD_1LF0LB_1RB1LE_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_06 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LD0LC_1RE0LA_1LB1RF_1RE---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RD0RC_1LE0RA_1RB1LF_1LE---_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_07 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LD0LC_1RE0RB_1LB1RF_1RE---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RD0RC_1LE0LB_1RB1LF_1LE---_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4912_08 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RE1LD_1LC0LC_1RG0RF_0RA1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LB_1LE1RD_1RC0RC_1LG0LF_0LA1LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4912_09 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RE1LD_1LC0LG_---0RF_0RA1RC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LB_1LE1RD_1RC0RG_---0LF_0LA1LC_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_10 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RE0LA_0LA1RF_1RE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1LE0RA_0RA1LF_1LE0LG_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_11 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RE0LA_0LA1RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1LE0RA_0RA1LF_1LE1LG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RE0LA_0LA1RF_1RE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1LE0RA_0RA1LF_1LE1LG_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4912_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA0LD_0LC1LE_1LF1RA_1LB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1LA0RD_0RC1RE_1RF1LA_1RB0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4912_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RE0LD_0LC1LE_1RA0RG_1RB1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_0LE0RD_0RC1RE_1LA0LG_1LB1LE_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4912_15 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RE0LD_0LC1LG_1RA---_1RB1RE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_0LE0RD_0RC1RG_1LA---_1LB1LE_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_16 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0LA_1RF1RD_0LA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0RA_1LF1LD_0RA0LG_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_17 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0LA_1RF1RD_0LA0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0RA_1LF1LD_0RA0LG_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_18 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0RG_1LB1RD_0LA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0LG_1RB1LD_0RA1LF_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4912_19 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1RA_1RE0LD_1LF0RC_---0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RC_1RD1LA_1LE0RD_1RF0LC_---0RG_1RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4912_20 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD0RA_1LE1RE_1LA0LE_---0LG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD0LA_1RE1LE_1RA0RE_---0RG_1RB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4912_21 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LE_1RB0LC_1LF0RD_1LC0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD0RE_1LB0RC_1RF0LD_1RC0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4912_22 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0LA_0RE0LD_1LF1RG_0LC1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD0RA_0LE0RD_1RF1LG_0RC1LB_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4912_23 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD1RA_1RE0LD_1LF1RG_1LD0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD1LA_1LE0RD_1RF1LG_1RD0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4912_24 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD1RB_0LE1LE_0RF0LD_0RG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD1LB_0RE1RE_0LF0RD_0LG0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
