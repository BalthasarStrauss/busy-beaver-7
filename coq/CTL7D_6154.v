(* CTL7D_6154.v — 23 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6154) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LE1LA_0RB1LD_1LF0RF_1RA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RE1RA_0LB1RD_1RF0LF_1LA0LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_01 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1LB_0RE0RC_1LF---_0LF1RB_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD1RB_0LE0LC_1RF---_0RF1LB_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6154_02 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LC0LD_0RE1RD_0LE1RF_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RC0RD_0LE1LD_0RE1LF_1LG---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_03 : ~halts (TM_from_str "1RB1RA_0RC1LG_0LD1RE_0RE0LD_1LF0RA_1LD1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_0RD1LE_0LE0RD_1RF0LA_1RD1RB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6154_04 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_0LE1RF_0RF0LF_0RA0LG_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_0RE1LF_0LF0RF_0LA0RG_0RE1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6154_05 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA0LD_0RE1LF_1LB1LG_1LE0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA0RD_0LE1RF_1RB1RG_1RE0RC_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_06 : ~halts (TM_from_str "1RB1RA_1RC0LG_0RD1LD_0RE0RA_0RF---_1LF0LB_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0LD1RD_0LE0LA_0LF---_1RF0RB_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_07 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_0RE---_1LF0LA_1LG1RG_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_0LE---_1RF0RA_1RG1LG_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6154_08 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0RB_1LE0LG_1RF0LC_0LE0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LA_1RD0LB_1RE0RG_1LF0RC_0RE0LB_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_09 : ~halts (TM_from_str "1RB1RC_1LC0RB_0RA0LD_0LE0LB_1LF0LG_0RB1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_0LA0RD_0RE0RB_1RF0RG_0LB1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_10 : ~halts (TM_from_str "1RB1RD_0RC0RB_0RD0LG_1LE0RF_0LE1RF_1LA---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_0LD0RG_1RE0LF_0RE1LF_1RA---_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_11 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_0RG1RF_0LD0LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_0LG1LF_0RD0RA_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_12 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_0RB0RD_1LF0RD_1LG1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_0LB0LD_1RF0LD_1RG1RB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_13 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LF_1RA---_0LF0LG_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RF_1LA---_0RF0RG_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_14 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RG1RE_0LA1LF_0LD0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LG1LE_0RA1RF_0RD0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_15 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LB1LD_1RA0LA_1RF1RD_---1RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_0RB1RD_1LA0RA_1LF1LD_---1LG_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_16 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD0LD_1LD1LB_1RG1LF_0RC0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD0RD_1RD1RB_1LG1RF_0LC0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6154_17 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD0RB_0LD0LE_1RA1LE_1RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD0LB_0RD0RE_1LA1RE_1LG0LA_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_18 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE0LF_1RA1LB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE0RF_1LA1RB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_19 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE1LD_1RE---_1LB0RA_0RD0RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE1RD_1LE---_1RB0LA_0LD0LG_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_20 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RE0RG_1RF1RD_1LA1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LE0LG_1LF1LD_1RA1LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_21 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LB1RD_1RA1RE_1LB0RE_0RC1LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RB1LD_1LA1LE_1RB0LE_0LC1RF_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6154_22 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LD_1LD1LB_1LF0RE_1RA---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0RD_1RD1RB_1RF0LE_1LA---_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
