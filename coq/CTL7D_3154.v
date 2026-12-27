(* CTL7D_3154.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3154) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_00 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LC_1RA0LC_1RA1RF_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0RC_1LA0RC_1LA1LF_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_01 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD0LE_1LE1RA_1LC1RF_0LC---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_0LD0RE_1RE1LA_1RC1LF_0RC---_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_02 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1RF_1LE1LF_0LF0LD_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD1LF_1RE1RF_0RF0RD_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3154_03 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0LE_1RE0RA_1LF0LC_1LC0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1LD0RE_1LE0LA_1RF0RC_1RC0RF_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_04 : ~halts (TM_from_str "1RB0RB_0LC0RF_0LF1LD_0LE---_0RA1LC_1RG0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LF_0RF1RD_0RE---_0LA1RC_1LG0RC_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3154_05 : ~halts (TM_from_str "1RB0RB_0RC0LB_1RD1LE_1LE1RA_1LG1LF_0LG---_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RB_1LD1RE_1RE1LA_1RG1RF_0RG---_0RA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_06 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LC0LD_1RA1LG_1RD1LF_0LE1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RC0RD_1LA1RG_1LD1RF_0RE1RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_07 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD0RF_0LE---_0RA0LF_1RE0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD0LF_0RE---_0LA0RF_1LE0RG_0RE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_08 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0LD_1RE0LC_0RG0RF_1RE0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_1RD0RD_1LE0RC_0LG0LF_1LE0LB_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_09 : ~halts (TM_from_str "1RB0RB_1LC---_1LD0LC_1LE0LA_1RF1RG_1RC1LG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_1RD0RC_1RE0RA_1LF1LG_1LC1RG_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_10 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LA0LD_1RE0LE_0RB1LG_0RD1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RA0RD_1LE0RE_0LB1RG_0LD1LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_11 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LA0LD_1RE0LE_0RF1LA_1LC1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0RA0RD_1LE0RE_0LF1RA_1RC1LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_12 : ~halts (TM_from_str "1RB0RB_1LC0RE_---1RD_1RG1LB_0LF1LE_1RD0LD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_---1LD_1LG1RB_0RF1RE_1LD0RD_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3154_13 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LG0LD_0RE0LE_1LF1LB_1RA1RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RG0RD_0LE0RE_1RF1RB_1LA1LC_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_14 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LF0LD_1LE0RD_0LC---_1RF1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RF0RD_1RE0LD_0RC---_1LF1LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_15 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_1RG1RF_0RD0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_1LG1LF_0LD0RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_16 : ~halts (TM_from_str "1RB0RB_1LC1RC_1LD0RA_1LE1LB_1RD0LF_0LD0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1RD0LA_1RE1RB_1LD0RF_0RD0RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_17 : ~halts (TM_from_str "1RB0RB_1LC1RE_1RF1LD_1LE0LG_1RA0LC_0RA1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1LF1RD_1RE0RG_1LA0RC_0LA1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3154_18 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD0RD_1RE0LD_1LA0RF_1RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1RD0LD_1LE0RD_1RA0LF_1LA0LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_19 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD---_1LE1RA_1RG1LA_0LE1RE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD---_1RE1LA_1LG1RA_0RE1LE_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_20 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD---_1LE1LA_0LF1LE_1RG0LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD---_1RE1RA_0RF1RE_1LG0RG_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3154_21 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD1RC_1RF0LE_1LD0LC_0RA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD1LC_1LF0RE_1RD0RC_0LA0LD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_22 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD0RE_1LE0LD_1RA1RF_---1LD_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1LD0LE_1RE0RD_1LA1LF_---1RD_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_23 : ~halts (TM_from_str "1RB0RC_0LA1RG_0LD1RA_0LE1LC_1RF1LD_1RG---_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LG_0RD1LA_0RE1RC_1LF1RD_1LG---_1LD0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3154_24 : ~halts (TM_from_str "1RB0RC_0LC---_---1LD_0LE0RE_1RF0LF_1RG1LA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_---1RD_0RE0LE_1LF0RF_1LG1RA_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
