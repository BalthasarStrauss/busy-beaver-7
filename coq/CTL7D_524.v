(* CTL7D_524.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 524) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_00 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD0LF_0LE1RA_1RF1LE_1RB0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD0RF_0RE1LA_1LF1RE_1LB0RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_01 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD0LF_1RE---_0LB1LF_1LE0LG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD0RF_1LE---_0RB1RF_1RE0RG_1LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_524_02 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD0RD_0LE---_1RA1LF_1RG0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD0LD_0RE---_1LA1RF_1LG0RG_0RE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_524_03 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD0RF_0LE0LD_1LB0LF_0LG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD0LF_0RE0RD_1RB0RF_0RG1LC_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_524_04 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RF_0LE---_1LA0LF_0LG0LB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD1LF_0RE---_1RA0RF_0RG0RB_1RC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_524_05 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1LE_1RE1LB_1LC1RF_0RG0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1RE_1LE1RB_1RC1LF_0LG0RC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_06 : ~halts (TM_from_str "1RB0RB_0RC1RD_1RD0LD_1RE1LG_1LF1LA_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LD_1LD0RD_1LE1RG_1RF1RA_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_07 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD1RA_1LB---_1LF0LE_0LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LE_1RD1LA_1RB---_1RF0RE_0RA0RG_1RC0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_524_08 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD1RF_1LE1LD_1RB0LD_0LG1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_0RD1LF_1RE1RD_1LB0RD_0RG1LA_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_524_09 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD1RF_1LE1LD_1RC0LD_0LG1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_0RD1LF_1RE1RD_1LC0RD_0RG1LA_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_10 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD0RD_0LE---_1RA0LF_1RA0LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RD0LD_0RE---_1LA0RF_1LA0RG_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_11 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1RF_0LE0LD_1RE0LC_0RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD1LF_0RE0RD_1LE0RC_0LA0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_12 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0LA_1RE0LE_0RF0LG_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0RA_1LE0RE_0LF0RG_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_13 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_14 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_15 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_16 : ~halts (TM_from_str "1RB0RB_1LA1LC_1RD0RF_1RG1LE_---0LF_1RD0LD_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_1LD0LF_1LG1RE_---0RF_1LD0RD_1RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_17 : ~halts (TM_from_str "1RB0RB_1LB0RC_0LD1LC_1RE0LE_1RF0LG_1LC1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0LC_0RD1RC_1LE0RE_1LF0RG_1RC1RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_18 : ~halts (TM_from_str "1RB0RB_1LB0RC_1RF0LD_1LE---_1LF0LA_1RA0LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0LC_1LF0RD_1RE---_1RF0RA_1LA0RG_1LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_19 : ~halts (TM_from_str "1RB0RB_1LB1LC_0RD---_1RG1LE_0LF0LE_0RD0LA_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1RC_0LD---_1LG1RE_0RF0RE_0LD0RA_1LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_20 : ~halts (TM_from_str "1RB0RB_1LB1RC_1RA0LD_1RB1LE_1LC0LF_0LG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1LC_1LA0RD_1LB1RE_1RC0RF_0RG1RD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_21 : ~halts (TM_from_str "1RB0RB_1LC---_1LB1LD_0LE0LD_0RF0LA_1LE1RG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_1RB1RD_0RE0RD_0LF0RA_1RE1LG_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_22 : ~halts (TM_from_str "1RB0RB_1LC---_1LD0LD_1RE0LA_1RE0RF_0LG1RF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_1RD0RD_1LE0RA_1LE0LF_0RG1LF_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_23 : ~halts (TM_from_str "1RB0RB_1LC0LA_0LA0LD_1RE0LE_0RF1LG_1LC1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RA_0RA0RD_1LE0RE_0LF1RG_1RC1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_524_24 : ~halts (TM_from_str "1RB0RB_1LC0LB_1LE1LD_1RB0RD_1RF0LC_0RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_1RE1RD_1LB0LD_1LF0RC_0LG0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
