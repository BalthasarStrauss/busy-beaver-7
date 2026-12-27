(* CTL7D_3958.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3958) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_00 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RA_0LF0LE_0LG0LD_1LE1LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LA_0RF0RE_0RG0RD_1RE1RF_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_01 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_1RE0RA_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_1LE0LA_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_02 : ~halts (TM_from_str "1RB0RE_1RC0LA_0LD0LE_0RF0LC_1LD0RG_1RA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_0RD0RE_0LF0RC_1RD0LG_1LA1LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_03 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RD_1RA1LB_1RG0RF_0LA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LD_1LA1RB_1LG0LF_0RA1LC_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_04 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RG_1RA0LE_1RD1LF_1RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LG_1LA0RE_1LD1RF_1LB0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_05 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0RA_1LA1LC_0RB---_0LG1RG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_0RD0LA_1RA1RC_0LB---_0RG1LG_1RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_06 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD1RC_0LE0LC_1RF1RA_0RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD1LC_0RE0RC_1LF1LA_0LA1RG_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3958_07 : ~halts (TM_from_str "1RB0RE_1RC0RD_1RD1RG_1LE0LD_1RA0LF_1RE1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1LD1LG_1RE0RD_1LA0RF_1LE1RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_08 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LD0RG_1RA0LE_1RD0LF_0LB0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RD0LG_1LA0RE_1LD0RF_0RB0LF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3958_09 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0LA_1LF0LE_1RF0LD_1RA0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0RA_1RF0RE_1LF0RD_1LA0LD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_10 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0LC_1LF1LA_1RD1RA_1RE1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD0RC_1RF1RA_1LD1LA_1LE1RC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3958_11 : ~halts (TM_from_str "1RB0RF_0LC0LD_0LD1LC_1RE1LD_1LF0RG_1RA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_0RD1RC_1LE1RD_1RF0LG_1LA1RF_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3958_12 : ~halts (TM_from_str "1RB0RF_0LC0LD_1RE1LD_0LC1LC_1LF0RC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_1LE1RD_0RC1RC_1RF0LC_1LG1RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_13 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RA1LD_0LE0LF_1LB0LG_0RD1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LB_1LA1RD_0RE0RF_1RB0RG_0LD1RC_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_14 : ~halts (TM_from_str "1RB0RF_0LC0RC_0LF0LD_1LE---_1LF0LE_1RG0LB_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_0RF0RD_1RE---_1RF0RE_1LG0RB_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_15 : ~halts (TM_from_str "1RB0RF_0RC---_0RD1RC_1RE0LD_1LF1RG_1LD1LF_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD1LC_1LE0RD_1RF1LG_1RD1RF_1LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_16 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RG_1LE0LC_1RA1LD_1RA0RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LG_1RE0RC_1LA1RD_1LA0LG_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_17 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RG_1LE0LC_1RA1LD_1RA1LB_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LG_1RE0RC_1LA1RD_1LA1RB_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_18 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LE_0RC0LF_1LF1RG_1RE0LD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1RE_0LC0RF_1RF1LG_1LE0RD_0LA0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_19 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_0LD0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_0RD0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_20 : ~halts (TM_from_str "1RB0RF_0RC0RB_1RD1RF_1LE1RG_1RA1LD_0RE1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LB_1LD1LF_1RE1LG_1LA1RD_0LE1LF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_21 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1RC0LD_1RG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1LC0RD_1LG0RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_22 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD0LD_0RE1LG_1LF1RD_1LA1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD0RD_0LE1RG_1RF1LD_1RA1RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_23 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1LF_0RE---_1LE1LC_1RA0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1RF_0LE---_1RE1RC_1LA0RG_1RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3958_24 : ~halts (TM_from_str "1RB0RF_1LB0RC_1RA1LD_0LC0LE_1LC0LG_0RB0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_1LA1RD_0RC0RE_1RC0RG_0LB0RD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
