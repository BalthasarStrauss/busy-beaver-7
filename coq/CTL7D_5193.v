(* CTL7D_5193.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5193) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5193_00 : ~halts (TM_from_str "1RB---_0LC0LF_0RF1LD_0RE0RA_1LB0LE_1RG0RD_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_0LF1RD_0LE0LA_1RB0RE_1LG0LD_1RE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5193_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LE1LG_0LF1RA_0RB0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LA1RD_1RE1RG_0RF1LA_0LB0RG_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_02 : ~halts (TM_from_str "1RB---_0LC0RC_0LD1LB_1RE0LE_0RF0LC_1RG0RA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0RD1RB_1LE0RE_0LF0RC_1LG0LA_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LC_0RE0LG_1LB1LA_1RD0RA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RC_0LE0RG_1RB1RA_1LD0LA_0RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LE1LD_1LB0RE_1RD1LA_0RG0LD_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RE1RD_1RB0LE_1LD1RA_0LG0RD_1RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5193_05 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1RD_0RB0RD_0LG1LA_1LC0LB_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RE1LD_0LB0LD_0RG1RA_1RC0RB_1RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_06 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE0LF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE0RF_0RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RA_1RB0LF_1RF1LE_1LD0LG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LA_1LB0RF_1LF1RE_1RD0RG_0RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RA_1RB0LF_1RF1RB_1LD0LG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LA_1LB0RF_1LF1LB_1RD0RG_0RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_09 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB0LG_1LB0RF_0RA1RD_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB0RG_1RB0LF_0LA1LD_0RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_10 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB0LG_1LB0RF_0RA1RG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB0RG_1RB0LF_0LA1LG_0RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5193_11 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0RG_1LA1LE_1RC1LF_0LD1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RA0LG_1RA1RE_1LC1RF_0RD1RG_1LB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5193_12 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0LC_0RE1RA_1LF1RB_0LG0RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD0RC_0LE1LA_1RF1LB_0RG0LE_1LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_13 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RG_1LE1LB_1LF1LE_0LG0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LG_1RE1RB_1RF1RE_0RG0LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_14 : ~halts (TM_from_str "1RB---_1LC0LB_0LE0LD_1LB0RG_1RF1LA_0RD1LE_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RE0RD_1RB0LG_1LF1RA_0LD1RE_0LF0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5193_15 : ~halts (TM_from_str "1RB---_1LC0LD_0RE1RD_0RC1RC_1RF1RB_1LG1RF_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LE1LD_0LC1LC_1LF1LB_1RG1LF_1RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_16 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE0RC_1RF0RA_1LG0LE_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_0LE0LC_1LF0LA_1RG0RE_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_17 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0RE0RC_1RF1LB_1RA1RD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_0LE0LC_1LF1RB_1LA1LD_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_18 : ~halts (TM_from_str "1RB---_1LC0RD_---1LD_1LE0RE_1LF1LA_0LG1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_---1RD_1RE0LE_1RF1RA_0RG1RF_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_19 : ~halts (TM_from_str "1RB---_1LC0RD_---1LD_1LE0RE_1LF1LA_0LG1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_---1RD_1RE0LE_1RF1RA_0RG1LG_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_20 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0LD_1RA1RE_1LF0RG_0RB0LF_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0RD_1LA1LE_1RF0LG_0LB0RF_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_21 : ~halts (TM_from_str "1RB---_1LC0RD_1RF1LA_1RG0RE_0RC1LF_0LG0LE_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LF1RA_1LG0LE_0LC1RF_0RG0RE_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_22 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1LA0LC_1LB1RF_0RG1RB_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1RA0RC_1RB1LF_0LG1LB_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_23 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE0LG_0RG0RB_1LG1RE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_1LE0RG_0LG0LB_1RG1LE_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5193_24 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LD_1RE1LG_1RA1RF_0RB1RE_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RD_1LE1RG_1LA1LF_0LB1LE_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
