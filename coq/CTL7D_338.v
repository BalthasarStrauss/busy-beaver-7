(* CTL7D_338.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 338) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD---_0RA1RE_1LF0RC_0LD0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD---_0LA1LE_1RF0LC_0RD0RG_1RA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_01 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD---_0RA1RE_1LF1LF_0LD0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD---_0LA1LE_1RF1RF_0RD0RG_1RA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD---_1LA1RD_0LF0LB_1RF0RG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD---_1RA1LD_0RF0RB_1LF0LG_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_338_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD0RF_1LA1LC_0LB0LC_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD0LF_1RA1RC_0RB0RC_0LG1LB_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_0LA0LB_1LD1RE_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD1LF_0RA0RB_1RD1LE_0LG0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_05 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RG_1LA0RF_1LD0LB_1RB0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD1LG_1RA0LF_1RD0RB_1LB0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_06 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LE0RB_0LF1LD_0LA1LG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD---_1RE0LB_0RF1RD_0RA1RG_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_07 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LE1RF_1LG0RD_1RE0RA_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD---_1RE1LF_1RG0LD_1LE0LA_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_08 : ~halts (TM_from_str "1RB0LE_0RC1RE_0LD0LG_1LA---_1RF0LC_1RB0RF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_0RD0RG_1RA---_1LF0RC_1LB0LF_1RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RD_0LA0LG_1LA0LF_0RC1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LD_0RA0RG_1RA0RF_0LC1RC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RE_1LA1RD_0RF0LC_1LC1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LE_1RA1LD_0LF0RC_1RC1LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_11 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1LA_1LA0RA_1LD0RF_1RG---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1RA_1RA0LA_1RD0LF_1LG---_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1LE_1RE1RC_0LF0RD_---1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1RE_1LE1LC_0RF0LD_---1RG_1RA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_13 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RA_0LA0RF_1LD0RG_---1LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1LA_0RA0LF_1RD0LG_---1RG_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LC_1LA---_0LC1LE_1RF0RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0RC_1RA---_0RC1RE_1LF0LG_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_15 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RA_1RE1LG_1LA0LD_1RA1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0LA_1LE1RG_1RA0RD_1LA1RA_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_16 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD1LE_1LA0RE_1LC1RD_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD1RE_1RA0LE_1RC1LD_0LG1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_17 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD---_1LD0LE_1RA0LA_1RD0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0LD---_1RD0RE_1LA0RA_1LD0LG_0RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LC1RD_---1LA_1LA0LA_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RC1LD_---1RA_1RA0RA_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_19 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RD1LE_1LA0LA_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_0LD1RE_1RA0RA_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_20 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LD0LE_1LA0LA_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RD0RE_1RA0RA_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_338_21 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LD1LE_1RD1LA_1RF0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RD1RE_1LD1RA_1LF0LG_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_22 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0LG_1LA1LA_1LA0LA_0LG1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0RG_1RA1RA_1RA0RA_0RG1LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_23 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RA_0LA0LD_0RC1LD_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LA_0RA0RD_0LC1RD_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_338_24 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RA_0LA0LD_0RC1LD_1RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LA_0RA0RD_0LC1RD_1LA0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
