(* CTL7D_5211.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5211) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5211_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RE0LD_1LB0LD_1RF0RG_1LC0RE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LE0RD_1RB0RD_1LF0LG_1RC0LE_0LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5211_01 : ~halts (TM_from_str "1RB---_0LC0LE_0RE0LD_1LB0LD_1RF0RG_1LD0RE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LE0RD_1RB0RD_1LF0LG_1RD0LE_0LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5211_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LB1LE_0RC0LF_0LG1LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LA1RD_1RB1RE_0LC0RF_0RG1RG_0LB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_03 : ~halts (TM_from_str "1RB---_0LC1LB_0LF1RD_1RE0RE_1LC0RG_1RA0LE_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0RF1LD_1LE0LE_1RC0LG_1LA0RE_0LD0LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_04 : ~halts (TM_from_str "1RB---_0LC1RG_1LG0RD_1RE0RF_0LF0LB_0RA1RC_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RG0LD_1LE0LF_0RF0RB_0LA1LC_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_05 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RB_0LE0LA_1RF0LG_1LG0LD_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LB_0RE0RA_1LF0RG_1RG0RD_1LF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_06 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE0LF_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE0RF_0RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_07 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE1LB_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE1RB_0RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_08 : ~halts (TM_from_str "1RB---_0RC0RE_0LC1LD_0LE1LG_1RF1LB_1RD1RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RC1RD_0RE1RG_1LF1RB_1LD1LA_0LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_09 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1RG_1LE0LE_0RF0LC_1LC0RA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1LG_1RE0RE_0LF0RC_1RC0LA_0LC1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RF_0LE1LF_1LF0RC_1RG0LD_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LF_0RE1RF_1RF0LC_1LG0RD_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_11 : ~halts (TM_from_str "1RB---_0RC1LG_0RD0RC_0LE1RB_1LE0LF_1LA1LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD0LC_0RE1LB_1RE0RF_1RA1RF_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5211_12 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0LF_0RC0LF_0LD0RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0RF_0LC0RF_0RD0LC_1LA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_13 : ~halts (TM_from_str "1RB---_0RC1RF_0RD1LC_1LE0RG_1LF0LC_0LG0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD1RC_1RE0LG_1RF0RC_0RG0LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_1LA1RE_0RF1RD_1RG0RB_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD1RB_1RA1LE_0LF1LD_1LG0LB_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_15 : ~halts (TM_from_str "1RB---_1LC0RD_1RD1LD_1LE0RE_1LF1LA_0LG1LF_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LD1RD_1RE0LE_1RF1RA_0RG1RF_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_16 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_0RE0LC_0LF1RC_1RC1RA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LG0RD_0LE0RC_0RF1LC_1LC1LA_1RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_17 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_0LE0LG_0RA1RB_1RD0RE_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_0RE0RG_0LA1LB_1LD0LE_0RB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_18 : ~halts (TM_from_str "1RB---_1LC0RG_0LE0LD_0RB0LG_0RF0LB_1RD1LA_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE0RD_0LB0RG_0LF0RB_1LD1RA_0RF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_19 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB0LE_0LA1RF_1RD0RB_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RB0RE_0RA1LF_1LD0LB_0LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_20 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_1RC0LC_1LB1RF_1RC1RA_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_1LC0RC_1RB1LF_1LC1LA_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_21 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LF1RE_0RD1RG_0RC1LB_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RB_0RF1LE_0LD1LG_0LC1RB_0LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_22 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LC0LF_0RF0RA_0RG0LC_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LE0RD_1RC0RF_0LF0LA_0LG0RC_0RG1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_23 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_1RA0LE_0LG0RC_0RE1RE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LF0RD_1LA0RE_0RG0LC_0LE1LE_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5211_24 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0RD_1LF0LB_0RE1RD_1LC0LG_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RA0LD_1RF0RB_0LE1LD_1RC0RG_0RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
