(* CTL7D_3774.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3774) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_00 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD1RC_1RE1LB_1LG0RC_---0LD_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD1LC_1LE1RB_1RG0LC_---0RD_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_01 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LD_0RE1LG_1LA0RF_0LC1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RD_0LE1RG_1RA0LF_0RC1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_0LD1RA_0RF1RG_1RD1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_0RD1LA_0LF1LG_1LD1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LC_1RE1LD_0RB1RE_0RG1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1RC_1LE1RD_0LB1LE_0LG1LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_04 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_0LE---_1RF1RB_1RB0RD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_0RE---_1LF1LB_1LB0LD_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_05 : ~halts (TM_from_str "1RB0LC_1LC---_1RA1LD_0LE0LE_1LF0LD_1RG1RC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LA1RD_0RE0RE_1RF0RD_1LG1LC_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_06 : ~halts (TM_from_str "1RB0LC_1LC0LB_0RD1LA_1RE1RD_1RF0LC_0LF0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_0LD1RA_1LE1LD_1LF0RC_0RF0LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_07 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LD0LC_0RE1LF_1RE0RA_0LG0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0RD0RC_0LE1RF_1LE0LA_0RG0RB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3774_08 : ~halts (TM_from_str "1RB0LC_1LC0RB_1RG1LD_1LE1LD_1RF1RA_---0RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1LG1RD_1RE1RD_1LF1LA_---0LA_0LE0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_09 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA0LF_1LG0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA0RF_1RG0LF_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LA1LB_1RB0RF_0RG0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_1RA1RB_1LB0LF_0LG0RD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA0LD_0RE1LE_1LB---_0LG0RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA0RD_0LE1RE_1RB---_0RG0LG_0LA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1RE1LA_---0LF_0RD0LG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1LE1RA_---0RF_0LD0RG_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LA0LD_1RE0LD_0RF0RG_0RB1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RA0RD_1LE0RD_0LF0LG_0LB1LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3774_14 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RB1LA_0RF0RE_1LB1RB_---0RG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LB1RA_0LF0LE_1RB1LB_---0LG_1RG1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_15 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LD_1RB1LG_0RF1LA_---1RB_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RD_1LB1RG_0LF1RA_---1LB_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_16 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1RD_0LE1LE_1RA1LD_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA1LD_0RE1RE_1LA1RD_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3774_17 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LD0LB_0LE1RA_1LF0RA_1LA---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RD0RB_0RE1LA_1RF0LA_1RA---_0LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_18 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0LG1LC_0LA0RF_0RB1RE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0RG1RC_0RA0LF_0LB1LE_1LB0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_19 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD0LF_0LE0RB_1LA1LG_0LE1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0LD0RF_0RE0LB_1RA1RG_0RE1RE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3774_20 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RF_1RE0LD_1RF1RG_1LA0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LF_1LE0RD_1LF1LG_1RA0LA_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_21 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RF_0LE0LD_1LA0RC_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LF_0RE0RD_1RA0LC_1LA0RG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3774_22 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RF_1RB0RA_1LG0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE0LF_1LB0LA_1RG0LG_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_23 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LC0RD_---1LE_0LF1RG_1RF0LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RC0LD_---1RE_0RF1LG_1LF0RE_0LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3774_24 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD0RB_1LE0LB_1LF1LD_1RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD0LB_1RE0RB_1RF1RD_1LA0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
