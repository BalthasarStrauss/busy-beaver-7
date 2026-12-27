(* CTL7D_4862.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4862) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_00 : ~halts (TM_from_str "1RB0RC_1LA---_1LE0RD_1LC1RG_0LF0RC_0LG1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RE0LD_1RC1LG_0RF0LC_0RG1RE_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_01 : ~halts (TM_from_str "1RB0RC_1LA1RC_1LG0LD_1RE1LD_0RF1LC_0RB0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LC_1RG0RD_1LE1RD_0LF1RC_0LB0RD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4862_02 : ~halts (TM_from_str "1RB0RC_1LA1RF_0LE0LD_1LC0LE_0RF1LG_1LB0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LF_0RE0RD_1RC0RE_0LF1RG_1RB0LA_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_03 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RG1LD_0RD1LE_0LF---_0LB1RF_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LG1RD_0LD1RE_0RF---_0RB1LF_0LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_04 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LD1RA_1LE1LG_0LF0LD_0RG1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RD1LA_1RE1RG_0RF0RD_0LG1LC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_05 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LD1RA_1LE1LG_0LF0LD_1RB1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RD1LA_1RE1RG_0RF0RD_1LB1LC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_06 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD0LB_1RA0RE_0LE1RF_1RC---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD0RB_1LA0LE_0RE1LF_1LC---_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_07 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD0LB_1RA0RE_0LF1RF_1RC---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD0RB_1LA0LE_0RF1LF_1LC---_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_08 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD0LB_1RA1RE_0RF0RB_---1RD_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD0RB_1LA1LE_0LF0LB_---1LD_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE---_1LA1LF_1LE1LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE---_1RA1RF_1RE1RG_0RA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_10 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LG0LD_1LE0LF_0RD1LB_1RG---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RG0RD_1RE0RF_0LD1RB_1LG---_0LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_11 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LE1LD_1RA---_0LF0RA_0RG1LF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RE1RD_1LA---_0RF0LA_0LG1RF_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RA_0LE---_1RA1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LA_0RE---_1LA1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_13 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LF0LD_0RE1LE_1RA1LG_0LE---_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1RF0RD_0LE1RE_1LA1RG_0RE---_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4862_14 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_1LE0RC_1RG0LF_1RB---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_1RE0LC_1LG0RF_1LB---_0LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4862_15 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_1LE0RC_1RG0LF_1RB---_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_1RE0LC_1LG0RF_1LB---_0LD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4862_16 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_1LE0RC_1RG1LF_0LB---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_1RE0LC_1LG1RF_0RB---_0LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_17 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RA1RD_---1RE_1RF1RC_1LB0LD_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LA1LD_---1LE_1LF1LC_1RB0RD_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_18 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RD0LD_1RE0LF_0LB---_1LG0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LD0RD_1LE0RF_0RB---_1RG0RF_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_19 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE0LG_1RF---_0RA1RE_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE0RG_1LF---_0LA1LE_1RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_20 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1LC0LE_1RF1LD_1RF1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_1RC0RE_1LF1RD_1LF1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4862_21 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RF0LD_1LE1LD_0LF1LG_1RA0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LF0RD_1RE1RD_0RF1RG_1LA0RB_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_22 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA1LD_0RE0LF_---0LB_1RF1LD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LA1RD_0LE0RF_---0RB_1LF1RD_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_23 : ~halts (TM_from_str "1RB0RD_0LC0LD_1RD0LD_1RE1LG_0LF0RA_1LB1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RD_1LD0RD_1LE1RG_0RF0LA_1RB1RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4862_24 : ~halts (TM_from_str "1RB0RD_0LC0RE_0LD1LC_1RA0LD_0LF1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0RD1RC_1LA0RD_0RF1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
