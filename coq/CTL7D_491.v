(* CTL7D_491.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 491) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_00 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RF_---0LE_1RB0LF_1RC0RC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA1LF_---0RE_1LB0RF_1LC0LC_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_01 : ~halts (TM_from_str "1RB0LG_0RC1LD_1RD0LA_1LE1RF_1RD1LE_1RC1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1LD0RA_1RE1LF_1LD1RE_1LC1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_491_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RA_1LE1RC_0LG1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LA_1RE1LC_0RG1RF_1RB---_1LB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_03 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RE_1LE---_1RF0LE_0LA0RB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LE_1RE---_1LF0RE_0RA0LB_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_491_04 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1RA_1LB---_1LF0RC_0RA1LD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1LA_1RB---_1RF0LC_0LA1RD_1RB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_05 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0LC_1LE---_1LF0LC_1RG0LA_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0RC_1RE---_1RF0RC_1LG0RA_1RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_06 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_1LF1LA_0LA0RA_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE---_1RF1RA_0RA0LA_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_07 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_1LF1LA_0LA1LB_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE---_1RF1RA_0RA1RB_1LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_08 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE0RC_0LA0LD_---1RD_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LA_1RE0LC_0RA0RD_---1LD_0RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_09 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RG_1LE0LE_1RB0LD_---1LB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1LG_1RE0RE_1LB0RD_---1RB_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_10 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD---_1RE0LF_1LF0RA_0LD1LD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD---_1LE0RF_1RF0LA_0RD1RD_1LG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_11 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD---_1RE0LF_1LF0RA_0LD1LD_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD---_1LE0RF_1RF0LA_0RD1RD_1LG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_12 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD0LF_0RE0RD_1LB1RA_1LC1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD0RF_0LE0LD_1RB1LA_1RC1RE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_13 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD0RA_0RE---_1LF1RA_1LB0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD0LA_0LE---_1RF1LA_1RB0RE_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_14 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD0RA_0RE---_1LF1RF_1LB0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD0LA_0LE---_1RF1LF_1RB0RE_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_15 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD0RF_0LE---_1LA1LF_1LC0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0RD0LF_0RE---_1RA1RF_1RC0RE_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_491_16 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0LF_1RE1RB_1LC0RD_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0RF_1LE1LB_1RC0LD_1RE0RG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_17 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD1RF_1LD0LE_1RF0LA_0RA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD1LF_1RD0RE_1LF0RA_0LA---_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_18 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0LC_0LE0RB_1LA1LF_0LD0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0RC_0RE0LB_1RA1RF_0RD0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_19 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0LE_1LE---_1LA0RF_1RG0RE_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0RE_1RE---_1RA0LF_1LG0LE_0LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_20 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RE_1RE0RB_0LF1LE_1LA1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LE_1LE0LB_0RF1RE_1RA1RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_21 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RA_0LE---_0LF0RC_1LA0RD_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LA_0RE---_0RF0LC_1RA0LD_0RD0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_22 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RG_0LE---_0LF1RE_0RA1LA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LG_0RE---_0RF1LE_0LA1RA_0LC0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_23 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0LD_1LE0RA_0LF0RC_1LA0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1LD0RD_1RE0LA_0RF0LC_1RA0RC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_491_24 : ~halts (TM_from_str "1RB0LG_0RC1RB_0LD1RB_0RE0LF_1LC0RA_1LD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0RD1LB_0LE0RF_1RC0LA_1RD0RA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
