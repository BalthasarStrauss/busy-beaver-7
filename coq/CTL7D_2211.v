(* CTL7D_2211.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2211) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LD_1LE0RG_1LG0LF_0LD1LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RD_1RE0LG_1RG0RF_0RD1RC_1LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2211_02 : ~halts (TM_from_str "1RB---_0LC0LA_0RC1LD_1RE0LB_1RB0RF_0RG1RE_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_0LC1RD_1LE0RB_1LB0LF_0LG1LE_1RG1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2211_03 : ~halts (TM_from_str "1RB---_0LC0LD_1LF1LA_1LC1LE_1LD0LG_1RG1RE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RF1RA_1RC1RE_1RD0RG_1LG1LE_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_04 : ~halts (TM_from_str "1RB---_0LC0LF_1RE1RD_1RC0RA_1LB0RE_1RB0LG_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LE1LD_1LC0LA_1RB0LE_1LB0RG_1LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_05 : ~halts (TM_from_str "1RB---_0LC0RF_0RE0RD_1RC0RE_1LF0RA_0LG0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE0LD_1LC0LE_1RF0LA_0RG0RF_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_06 : ~halts (TM_from_str "1RB---_0LC1LB_1LD1LC_0RE0LB_0RF1RE_1RA1RG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RD1RC_0LE0RB_0LF1LE_1LA1LG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_07 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LB_0RE1LF_1LA1RD_---0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RB_0LE1RF_1RA1LD_---0RG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_08 : ~halts (TM_from_str "1RB---_0LC1LD_1LF1LD_0LE0RG_1LC0LB_1LA0LB_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1RF1RD_0RE0LG_1RC0RB_1RA0RB_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_09 : ~halts (TM_from_str "1RB---_0RC0LA_0LD1RG_1LE---_1LB0RF_1RE0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_0RD1LG_1RE---_1RB0LF_1LE0RG_1RF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_10 : ~halts (TM_from_str "1RB---_0RC0LB_0LD0RF_1LE1LA_1RC1LD_1RG0RG_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_0RD0LF_1RE1RA_1LC1RD_1LG0LG_0LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2211_11 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RF_1LE1RG_1LC0LE_0RB1LE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LF_1RE1LG_1RC0RE_0LB1RE_0RC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_12 : ~halts (TM_from_str "1RB---_0RC0LC_1LA1LD_1LE0LB_0RF1RE_1LG1RF_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RA1RD_1RE0RB_0LF1LE_1RG1LF_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_13 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_0LE0LD_1RF0LC_1RE0LD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LG_0RE0RD_1LF0RC_1LE0RD_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RD_1RE0LC_0RF1LB_0RG0RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LD_1LE0RC_0LF1RB_0LG0LA_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_15 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_1LF1LD_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RA_1RE0LB_1RF1RD_0RA1RG_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_16 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_1LF1LD_1LB0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RA_1RE0LB_1RF1RD_1RB0RG_1LF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2211_17 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_1RE0RG_0LF0RB_1LC1RF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_1LE0LG_0RF0LB_1RC1LF_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_18 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_0RE0RA_1LF0LF_1LG0LE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_0LE0LA_1RF0RF_1RG0RE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_19 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LE_1LC1RF_1LC0LC_0RG0RB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RE_1RC1LF_1RC0RC_0LG0LB_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_20 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LG_0RE0RA_1LF0RB_1LB0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RG_0LE0LA_1RF0LB_1RB0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_21 : ~halts (TM_from_str "1RB---_0RC0LG_1LB1RD_1RE0LC_0RF1LC_1RC1RA_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RB1LD_1LE0RC_0LF1RC_1LC1LA_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_22 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LG_0LE0LD_0LF0LC_1RF0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RG_0RE0RD_0RF0RC_1LF0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_23 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_1RE0LF_0LB1LF_1RG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_1LE0RF_0RB1RF_1LG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2211_24 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_1RE0RB_0LF0LG_0RG1LE_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RD_1LE0LB_0RF0RG_0LG1RE_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
