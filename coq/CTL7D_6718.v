(* CTL7D_6718.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6718) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_00 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_0RE0RA_1RF1LG_0LE1LB_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_0LE0LA_1LF1RG_0RE1RB_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_01 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_0RE0RA_1RF1LG_0LE1RB_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_0LE0LA_1LF1RG_0RE1LB_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0LE0LD_1RF0LF_0RB1RB_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0RE0RD_1LF0RF_0LB1LB_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_03 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LG_0RE1RB_1RF1RA_1LC0LC_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0RG_0LE1LB_1LF1LA_1RC0RC_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_04 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LE_1RE1LB_1RF1LF_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RE_1LE1RB_1LF1RF_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_05 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LF_1LE1LB_0LA1LE_---1LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RF_1RE1RB_0RA1RE_---1RG_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_06 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1LF_1LE0LB_0RB0LC_1RE0LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD1RF_1RE0RB_0LB0RC_1LE0RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6718_07 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LC_1RA0RE_1LC1RG_1LD1RF_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RC_1LA0LE_1RC1LG_1RD1LF_1LE1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0RB1LE_1RF0LE_1LG0LD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0LB1RE_1LF0RE_1RG0RD_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6718_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_0LA0LE_0LC1LF_0LB1RB_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_0RA0RE_0RC1RF_0RB1LB_0LD1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6718_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_0LD0LE_1RA1RC_1LE1RF_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_0RD0RE_1LA1LC_1RE1LF_0LC0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_11 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LG_1LE1LD_1RF0LC_0RA1RF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RG_1RE1RD_1LF0RC_0LA1LF_1RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_12 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LG_1LE1LD_1RF0LC_0RA1RF_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RG_1RE1RD_1LF0RC_0LA1LF_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6718_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1LA1LE_1RF0LE_1LF0LD_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1RA1RE_1LF0RE_1RF0RD_0LG1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6718_14 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_0LD0LE_0LE1LF_1LA0LF_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD1LG_0RD0RE_0RE1RF_1RA0RF_1RG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_15 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1RE_1LD0LB_0RE0LF_0RB1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD1LE_1RD0RB_0LE0RF_0LB1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_16 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RF_0RB0LB_0LA1RD_1LG0LF_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LF_0LB0RB_0RA1LD_1RG0RF_0RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_17 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE1RF_1RG1LF_0LE0RC_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RE1LF_1LG1RF_0RE0LC_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_18 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF0LE_0RA1LC_1RG0RA_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF0RE_0LA1RC_1LG0LA_0RD1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_19 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RF0LE_0LF0RE_1LC0RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LF0RE_0RF0LE_1RC0LA_1RB1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6718_20 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LG_1RE1LE_0RC0RF_0RG0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RG_1LE1RE_0LC0LF_0LG0RC_1LA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6718_21 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RD_0RB1LE_0LB0LA_0LG0RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LD_0LB1RE_0RB0RA_0RG0LG_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_22 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_1RC0RC_1LF0RA_1LD0LC_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_1LC0LC_1RF0LA_1RD0RC_0LE1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6718_23 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LD_1RE0LG_0RF0RA_1LF1LB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RD_1LE0RG_0LF0LA_1RF1RB_1LB1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6718_24 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RG_0LE1RG_1RD0LF_1RA1LD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LG_0RE1LG_1LD0RF_1LA1RD_0LE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
