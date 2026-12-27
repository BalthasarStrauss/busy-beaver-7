(* CTL7D_5974.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5974) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5974_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA1RD_0RB---_1RG0RE_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LE_1RA1LD_0LB---_1LG0LE_1RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LB1LD_1LA1LG_0RC1RF_1LB0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RB1RD_1RA1RG_0LC1LF_1RB0LF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5974_02 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1LC_1LE0RG_1LF0LE_1RG0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1RC_1RE0LG_1RF0RE_1LG0RC_1LA1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5974_03 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD1RG_1LA0LD_0RF1LC_1LA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD1LG_1RA0RD_0LF1RC_1RA1LF_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LD0RA_0RG1LE_1LF0LE_1LD1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RD0LA_0LG1RE_1RF0RE_1RD1RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_05 : ~halts (TM_from_str "1RB0LB_0LC0RG_0LD1LB_1LE---_1LF0LE_1LG1RE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0RD1RB_1RE---_1RF0RE_1RG1LE_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_06 : ~halts (TM_from_str "1RB0LB_0RC0RB_0RD1RD_1LE0LF_0LE0RA_1LF1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_0LD1LD_1RE0RF_0RE0LA_1RF1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_07 : ~halts (TM_from_str "1RB0LB_0RC1LB_0RD0LC_1RE---_1LF0RE_1LG1LD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RB_0LD0RC_1LE---_1RF0LE_1RG1RD_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_08 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RC_0LE1LA_1RB0RB_1LG1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LC_0RE1RA_1LB0LB_1RG1RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_09 : ~halts (TM_from_str "1RB0LB_0RC1RE_0RD1RE_1RE---_1LF0RE_1LG1LD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_0LD1LE_1LE---_1RF0LE_1RG1RD_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_10 : ~halts (TM_from_str "1RB0LB_1LC0RA_1RE1LD_0LC1RA_1LF0RE_1LG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1LE1RD_0RC1LA_1RF0LE_1RG1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RD0LD_1LA0RA_1RF1RD_---0RG_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LD0RD_1RA0LA_1LF1LD_---0LG_1RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_12 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD0RF_1LE0RB_1LA0LE_0LE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD0LF_1RE0LB_1RA0RE_0RE0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_13 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD---_0LE0LE_0RF1LE_0RA1LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_0RD---_0RE0RE_0LF1RE_0LA1RC_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_14 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LF1LD_0LE1LG_0LF---_1RG0RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_0RF1RD_0RE1RG_0RF---_1LG0LG_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_15 : ~halts (TM_from_str "1RB0LC_0LC1RD_0RF1LA_0RE---_1LB0LB_1LC1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_0LF1RA_0LE---_1RB0RB_1RC1LG_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_16 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LF0RD_1RE---_1LF1RC_1LG0LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_0RF0LD_1LE---_1RF1LC_1RG0RG_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_17 : ~halts (TM_from_str "1RB0LC_0RC1RD_0LD0RG_1LE---_1LF0LE_0LA0LA_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0RD0LG_1RE---_1RF0RE_0RA0RA_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_18 : ~halts (TM_from_str "1RB0LC_0RC1RD_0LD0RG_1LE---_1LF0LE_0LA0LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0RD0LG_1RE---_1RF0RE_0RA0RG_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_19 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0RB_1LB0LE_---1LF_1LC1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD0LB_1RB0RE_---1RF_1RC1RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5974_20 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0LC_0LE0RF_1LB0RC_0RG---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0RC_0RE0LF_1RB0LC_0LG---_0LE1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_21 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5974_22 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LA_0RE0RG_0LB1RF_0RD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RA_0LE0LG_0RB1LF_0LD1LA_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5974_23 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RC1LD_1LE0LA_1LF---_1LG0RF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LC1RD_1RE0RA_1RF---_1RG0LF_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5974_24 : ~halts (TM_from_str "1RB0LC_1LC0LB_1LG0RD_1RG0RE_1RF---_0RB1RD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1RG0LD_1LG0LE_1LF---_0LB1LD_1LA1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
