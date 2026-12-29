(* CTL7D_6566.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6566) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_00 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_1RA1RG_1LF1LE_0RG1RA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_1LA1LG_1RF1RE_0LG1LA_1RC0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RD_1RA0LA_1LD0LF_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LD_1LA0RA_1RD0RF_1RA1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6566_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0LD_1LC1LB_1LB1RF_1RG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0RD_1RC1RB_1RB1LF_1LG---_0LA0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_03 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LF0LD_1LE1LG_0RB1RA_---0LA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RF0RD_1RE1RG_0LB1LA_---0RA_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1LF1RE_0LA0RD_0LA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1RF1LE_0RA0LD_0RA0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RA_1LE1RE_0LA1RF_1LB---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LA_1RE1LE_0RA1LF_1RB---_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6566_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LC1RD_0RB0RE_1LF0LD_0LA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RC1LD_0LB0LE_1RF0RD_0RA0RE_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_07 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0RF_1LE1RE_0LA0RD_1RG---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD0LF_1RE1LE_0RA0LD_1LG---_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_08 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LC0LE_1LF1LG_---0LB_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD0LB_1RC0RE_1RF1RG_---0RB_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6566_09 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RG0RD_1RE---_1LF1LA_0RB0LE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LG0LD_1LE---_1RF1RA_0LB0RE_1LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6566_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RG_1RE1RA_1LA0LC_0LE1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LG_1LE1LA_1RA0RC_0RE1RB_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_11 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RA_1LE1RF_0LA1LE_0LA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LA_1RE1LF_0RA1RE_0RA0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_12 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD1RF_1LE0RB_1LA0RC_0RE1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD1LF_1RE0LB_1RA0LC_0LE1LE_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_13 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0RD_0RG1RE_1RF1LF_0LA1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0LD_0LG1LE_1LF1RF_0RA1LC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6566_14 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LG_0LE1LC_1LF1LD_1RA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0RG_0RE1RC_1RF1RD_1LA0RC_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6566_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_0RF0LD_1LE0RE_1LB1RG_0LE1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_0LF0RD_1RE0LE_1RB1LG_0RE1LA_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6566_16 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0RC_0LC1LF_1LE1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0LC_0RC1RF_1RE1RG_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_17 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD---_1LD1LE_1LF0LF_0RG1RD_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1RD---_1RD1RE_1RF0RF_0LG1LD_0RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6566_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LF1LD_0LE0LG_1RC0RC_1LE0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RF1RD_0RE0RG_1LC0LC_1RE0LB_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_19 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD0LA_1LE1LC_1LA0LF_0LD1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD0RA_1RE1RC_1RA0RF_0RD1LA_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_20 : ~halts (TM_from_str "1RB0RB_1RC1LG_0LD0RF_1LA0LE_1LB0LB_0RA---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_0RD0LF_1RA0RE_1RB0RB_0LA---_1RD1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6566_21 : ~halts (TM_from_str "1RB0RC_1LA1RF_1LD0LC_1LE0LA_0RF1LA_0RC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LF_1RD0RC_1RE0RA_0LF1RA_0LC0LG_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_22 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RA0LD_0LB0LE_0LA1LF_---0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LC_1LA0RD_0RB0RE_0RA1RF_---0RG_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_23 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD1RF_0LE1LF_1RA0LF_0LE0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD1LF_0RE1RF_1LA0RF_0RE0LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6566_24 : ~halts (TM_from_str "1RB0RD_0RC1RB_0RD0RB_1LD0LE_1LF0LB_0LA0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LB_0LD0LB_1RD0RE_1RF0RB_0RA0RG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
