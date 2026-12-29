(* CTL7D_6862.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6862) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_00 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LG_1LE1RF_0LF1LE_0RG0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RG_1RE1LF_0RF1RE_0LG0RE_1LB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6862_01 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RC_1LG0RE_0RA0RF_1RG1RD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LC_1RG0LE_0LA0LF_1LG1LD_1RB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_02 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0LE_1LC0RG_1RF0LB_1RA0RB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0RE_1RC0LG_1LF0RB_1LA0LB_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6862_03 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_0RC0LE_1RG1LF_1LA0LF_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LG_0LC0RE_1LG1RF_1RA0RF_0RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6862_04 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF1LE_0LG0RC_1LG0RA_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF1RE_0RG0LC_1RG0LA_1RB0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6862_05 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0LG1LC_1LB1RE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0RG1RC_1RB1LE_1RF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_06 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RE_0RE0LG_1LF0RG_1RB0LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LE_0LE0RG_1RF0LG_1LB0RB_1LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6862_07 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RA1LE_0LD0LC_1LC0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LA1RE_0RD0RC_1RC0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_08 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LD_1LE1LA_1LF1LE_1RB0RC_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0RD_1RE1RA_1RF1RE_1LB0LC_1RG0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6862_09 : ~halts (TM_from_str "1RB0LA_0LC0LE_0RG0LD_1RE---_0RF1LA_1RG0RB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_0LG0RD_1LE---_0LF1RA_1LG0LB_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6862_10 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RA1RD_1LE1LA_0LC0LD_1RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1LA1LD_1RE1RA_0RC0RD_1LG0LD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6862_11 : ~halts (TM_from_str "1RB0LA_0RC0LG_0RD1RC_1LE0LA_1LF---_1LB0RB_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RG_0LD1LC_1RE0RA_1RF---_1RB0LB_0RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_12 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_1RA1RE_1RF1RA_1LG0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1RA_1LA1LE_1LF1LA_1RG0LG_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_13 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_1RA1RE_1RF1RA_1RB0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1RA_1LA1LE_1LF1LA_1LB0LG_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_14 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE---_0RE1RF_1LC0LG_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE---_0LE1LF_1RC0RG_0RB1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_15 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE---_0RE1RF_1LG0LB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE---_0LE1LF_1RG0RB_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_16 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE1LG_0RE1RF_1LC0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE1RG_0LE1LF_1RC0RD_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_17 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE1RG_0RE1RF_1LC1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE1LG_0LE1LF_1RC1RD_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_18 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE1RG_0RE1RF_1LD0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE1LG_0LE1LF_1RD0RB_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_19 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1RG_1RE---_0RE1RF_1LG0LB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1LG_1LE---_0LE1LF_1RG0RB_0RG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_20 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LD1LA_0RE---_1RF0LE_0RF1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1RD1RA_0LE---_1LF0RE_0LF1LG_1RC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6862_21 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RD0RD_1LE1RG_0LF0LA_1LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0LC_1LD0LD_1RE1LG_0RF0RA_1RA1LG_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6862_22 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RF0RD_1LE1RE_0LF1RG_1LA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0LC_1LF0LD_1RE1LE_0RF1LG_1RA1LD_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_23 : ~halts (TM_from_str "1RB0LA_1LC0LD_---0LD_0LE1LA_1RF---_0RF1RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_---0RD_0RE1RA_1LF---_0LF1LG_1RD0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6862_24 : ~halts (TM_from_str "1RB0LA_1LC0LD_---0LD_0LE1LA_1RF1LG_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_---0RD_0RE1RA_1LF1RG_0LF1LG_1RE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
