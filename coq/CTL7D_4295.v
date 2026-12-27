(* CTL7D_4295.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4295) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4295_00 : ~halts (TM_from_str "1RB0LB_0RC0LA_1RD0LC_1LE0RG_1RA0LF_1LC0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1LD0RC_1RE0LG_1LA0RF_1RC0RF_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_01 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RA_0LE0RC_1RD1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD1LA_0RE0LC_1LD1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4295_02 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD1RE_0LA0RC_0RD1RF_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD1LE_0RA0LC_0LD1LF_1RD1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_03 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RC_0LE1LA_1RF1LE_0RC1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LC_0RE1RA_1LF1RE_0LC1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_04 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0LC_1LE0LE_1RF0LD_0RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LG_1LD0RC_1RE0RE_1LF0RD_0LA0LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_05 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LE1RD_1LA1RE_1RF1RC_0LA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1RE1LD_1RA1LE_1LF1LC_0RA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4295_06 : ~halts (TM_from_str "1RB0LB_1LC0RA_---0LD_0LE1LC_0LF0LE_0LG0RA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_---0RD_0RE1RC_0RF0RE_0RG0LA_1LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4295_07 : ~halts (TM_from_str "1RB0LB_1LC0RA_---1LD_1RE0RA_0LF0LE_0LG0RA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_---1RD_1LE0LA_0RF0RE_0RG0LA_1LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LC_0RE1RF_---1LB_1LF0RG_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RC_0LE1LF_---1RB_1RF0LG_1RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4295_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_1LB0LG_1LA1LE_0RA1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LE1RD_1RB0RG_1RA1RE_0LA1LA_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LD_1RE1LC_0RF1RA_---0LC_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0RD_1LE1RC_0LF1LA_---0RC_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_11 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LE1LD_1LE1LC_1RA1RB_0RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RE1RD_1RE1RC_1LA1LB_0LG0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_12 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RF_1RA1LE_0LA0RD_1RE1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LF_1LA1RE_0RA0LD_1LE1RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_13 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0RE_1RB1LA_---1RF_1LF0LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0LE_1LB1RA_---1LF_1RF0RG_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_14 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD0RA_1LE---_1LB0RF_0LG1RF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1LD0LA_1RE---_1RB0LF_0RG1LF_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_15 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD0RB_0RE0RG_0RF1RC_1LA1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_1LD0LB_0LE0LG_0LF1LC_1RA1LF_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4295_16 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RF_1LB1RE_0RD0RC_0LE0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0LF_1RB1LE_0LD0LC_0RE0LG_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4295_17 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RF_1LB1RE_0RD0RC_1LB0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0LF_1RB1LE_0LD0LC_1RB0LG_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_18 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1RG_1LE0LF_0RB0RF_1LA1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD1LG_1RE0RF_0LB0LF_1RA1LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4295_19 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0LB_1LA0LE_0RG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0RB_1RA0RE_0LG0RE_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4295_20 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0LB_1LA0LE_1RG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0RB_1RA0RE_1LG0RE_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_21 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LC_1RE0LG_0LB1LE_1RB1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RC_1LE0RG_0RB1RE_1LB1LE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_22 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0LF_0LE0RA_0RF0LC_1LB---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD0RF_0RE0LA_0LF0RC_1RB---_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4295_23 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD1LC_1LE1RC_0LF0LE_1RG0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD1RC_1RE1LC_0RF0RE_1LG0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
