(* CTL7D_5238.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5238) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0LC_1LE0RA_0LF1LC_1LD0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0RC_1RE0LA_0RF1RC_1RD0RB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5238_01 : ~halts (TM_from_str "1RB0RF_0LC---_0RA0LD_1LE0RA_1LC0LB_1LF1RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_0LA0RD_1RE0LA_1RC0RB_1RF1LG_0LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_02 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LC_1RE0RC_1LB1RF_0LG---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RA_1LD0RC_1LE0LC_1RB1LF_0RG---_1RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5238_03 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LD1LE_0LF1LE_0RG0LE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RD1RE_0RF1RE_0LG0RE_1LC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5238_04 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD1LG_0LE0LF_1LA0LC_0LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD1RG_0RE0RF_1RA0RC_0RD1LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5238_05 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1RE1LC_1RG1LA_1RG0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1LE1RC_1LG1RA_1LG0RB_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5238_06 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RD1LB_0LE0RE_0LB0RA_0RG1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LD1RB_0RE0LE_0RB0LA_0LG1RB_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE1LA_0RA0LF_0LG1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE1RA_0LA0RF_0RG1LB_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1RE0LA_0RA0RG_0LD1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD0RC_1LE0RA_0LA0LG_0RD1LA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LE0LA_1RB1RA_1LB0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RG0RD_1RE0RA_1LB1LA_1RB0RF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5238_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RE1LD_1RC0LE_0LD1LF_1RB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LE1RD_1LC0RE_0RD1RF_1LB0RG_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_11 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0LE0LG_1LC0RG_1RA---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0RE0RG_1RC0LG_1LA---_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RA_0LE1RB_0LA0LG_1LD---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LA_0RE1LB_0RA0RG_1RD---_1RB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_13 : ~halts (TM_from_str "1RB0RG_0LB1LC_0RD1LF_1LF0LE_1LD1RA_1RE0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1RC_0LD1RF_1RF0RE_1RD1LA_1LE0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5238_14 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LF0LD_1LE---_0LC1RA_1RA1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_1RF0RD_1RE---_0RC1LA_1LA1RD_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5238_15 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1RA_1LE1LE_1RC1LF_0LG1LF_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD1LA_1RE1RE_1LC1RF_0RG1RF_0LE0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_16 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LE_1LE1RA_0LC0LF_0LA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1RE_1RE1LA_0RC0RF_0RA0LB_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_17 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA0RD_1RE0LF_1LD1RA_0LA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA0LD_1LE0RF_1RD1LA_0RA0RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_18 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1LD_1RE0LD_1LF1RA_---0LC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1RD_1LE0RD_1RF1LA_---0RC_0LB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5238_19 : ~halts (TM_from_str "1RB0RG_0RC0RG_1LD---_0LE1RA_1LF0LC_1RB1LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LG_1RD---_0RE1LA_1RF0RC_1LB1RC_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_20 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RA_0LE0RC_0LF0LD_1RA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LA_0RE0LC_0RF0RD_1LA0RF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5238_21 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LE1LD_0RF1LC_---1LG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RD_1RE1RD_0LF1RC_---1RG_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_22 : ~halts (TM_from_str "1RB0RG_1LC0LA_1LD1LD_1RE0LF_0RA0RD_1LD0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_1RD1RD_1LE0RF_0LA0LD_1RD0RB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_23 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0LD_1LB0LD_1RB1RF_0RE0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0RD_1RB0RD_1LB1LF_0LE0LA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5238_24 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RD1RB_1LE0RA_1LF0LE_1RD0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LD1LB_1RE0LA_1RF0RE_1LD0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
