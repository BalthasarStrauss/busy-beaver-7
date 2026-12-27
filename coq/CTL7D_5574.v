(* CTL7D_5574.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5574) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_00 : ~halts (TM_from_str "1RB---_0LC0LD_1RF0LD_0LE0RC_1LC1RB_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LF0RD_0RE0LC_1RC1LB_0LG1LF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1LB_0RC1LA_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1RB_0LC1RA_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_02 : ~halts (TM_from_str "1RB---_0LC1LD_1RF0LD_0RE1LB_1RC1RG_1LF1RE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1LF0RD_0LE1RB_1LC1LG_1RF1LE_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_03 : ~halts (TM_from_str "1RB---_0LC1RD_0LG0RD_0RE0RB_1LF0RC_1LG0LF_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0RG0LD_0LE0LB_1RF0LC_1RG0RF_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5574_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RG_0LG1LE_0RF1LF_0RG0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LG_0RG1RE_0LF1RF_0LG0LG_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5574_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RG_0LG1LE_0RF1LF_1RE0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LG_0RG1RE_0LF1RF_1LE0LG_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_06 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RG_1LE1RC_1LF0LA_1LB0LD_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0LG_1RE1LC_1RF0RA_1RB0RD_1RD0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_07 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_0LD1RA_1LE1LC_0RG0RF_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_0RD1LA_1RE1RC_0LG0LF_1RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_0LD0LE_1RA0RE_1LF1LG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_0RD0RE_1LA0LE_1RF1RG_0LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_09 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RB_1LE0RD_1LG1LF_0LF1RA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LB_1RE0LD_1RG1RF_0RF1LA_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_10 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LF_1LD0RE_1LC1RE_0RB1LG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RF_1RD0LE_1RC1LE_0LB1RG_1RE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_11 : ~halts (TM_from_str "1RB---_0RC0RE_0RD---_0RE1LG_1LF0RG_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0LD---_0LE1RG_1RF0LG_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_12 : ~halts (TM_from_str "1RB---_0RC0RE_1LD---_0LD1RA_0RB0RF_1LF0RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD---_0RD1LA_0LB0LF_1RF0LG_1RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RE_0LD1RA_0RF0RG_1LG1RC_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LE_0RD1LA_0LF0LG_1RG1LC_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_14 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_0LD1RA_0RF1LC_1LF0RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_0RD1LA_0LF1RC_1RF0LG_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_15 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RB_1LE1RD_0LB1LF_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LB_1RE1LD_0RB1RF_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_16 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RG_0LE0LG_0RF0LD_0RA1RB_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LG_0RE0RG_0LF0RD_0LA1LB_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_17 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0RB_0RE0RG_1LF---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0LD0LB_0LE0LG_1RF---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5574_18 : ~halts (TM_from_str "1RB---_0RC1LG_0RD0RA_0LE1RB_1LD1RF_1RE0LF_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD0LA_0RE1LB_1RD1LF_1LE0RF_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5574_19 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RA_1RE1RC_1LF0LD_0LD0LB_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD1LA_1LE1LC_1RF0RD_0RD0RB_1LE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_20 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LD_1LE0RB_0LF0LE_1RG0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RD_1RE0LB_0RF0RE_1LG0RC_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_21 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1LA_1LE0LG_1RE1LF_1LD1LC_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1RA_1RE0RG_1LE1RF_1RD1RC_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_22 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1LD_1LB0LA_0RG0RF_1LB1RE_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE1RD_1RB0RA_0LG0LF_1RB1LE_1RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_23 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_0LF0RE_0RF1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_0RF0LE_0LF1LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5574_24 : ~halts (TM_from_str "1RB---_1LC0LE_1LE1LD_1LA0LG_1RF0RE_0RG1RF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RE1RD_1RA0RG_1LF0LE_0LG1LF_1RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
