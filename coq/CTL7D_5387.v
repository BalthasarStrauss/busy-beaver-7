(* CTL7D_5387.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5387) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LG1LA_1LF0RE_1RD0RG_1LB0LF_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RG1RA_1RF0LE_1LD0LG_1RB0RF_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_01 : ~halts (TM_from_str "1RB---_0LC0RC_0LD1LB_1RE0LE_0RF0LC_1RG0RA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0RD1RB_1LE0RE_0LF0RC_1LG0LA_1LA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LF1LD_1RE0LF_0RG1RA_0LD0LE_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RF1RD_1LE0RF_0LG1LA_0RD0RE_1RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_03 : ~halts (TM_from_str "1RB---_0LC1RE_1LE0RD_1LB0LA_1RF0LG_0RB0RE_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RE0LD_1RB0RA_1LF0RG_0LB0LE_0LA1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_04 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_0RE1LF_1RF1LG_1LG1RB_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LA_0LE1RF_1LF1RG_1RG1LB_1LG0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5387_05 : ~halts (TM_from_str "1RB---_0RC0LG_1LB1RD_1RE0LB_1RF0RA_1RG0LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RB1LD_1LE0RB_1LF0LA_1LG0RF_1RD0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_06 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LC_0LE1LF_1LE1RD_1LA0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RC_0RE1RF_1RE1LD_1RA0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RA_1LE0LE_1LF1LC_0RG0LC_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LA_1RE0RE_1RF1RC_0LG0RC_0RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_08 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_0LE1LD_1RA1LC_1LG0RB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_0RE1RD_1LA1RC_1RG0LB_0LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_09 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_0LE1LD_1RA1LC_1LG0RB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_0RE1RD_1LA1RC_1RG0LB_1LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_10 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1LE0LD_0RF0LE_1LC1RA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LE_1RE0RD_0LF0RE_1RC1LA_0LF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_11 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1LE0LD_0RF0LE_1LC1RA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LG_1RE0RD_0LF0RE_1RC1LA_0LF1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_12 : ~halts (TM_from_str "1RB---_1LB0LC_0LD0LE_0RE1LG_1RF0RA_0RG1RD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_0RD0RE_0LE1RG_1LF0LA_0LG1LD_0RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5387_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF1RC_1RD1LC_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF1LC_1LD1RC_0RC0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_14 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LB1LC_0RA0LG_0RE0RC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE0RD_1RB1RC_0LA0RG_0LE0LC_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_15 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0RD_1RA1RB_0RD0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0LD_1LA1LB_0LD0LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_0LE1LD_1LA0LG_1LF1RB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1RD_0RE1RD_1RA0RG_1RF1LB_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_17 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_0LE1LD_1LF0LG_1RB1RB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1RD_0RE1RD_1RF0RG_1LB1LB_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_18 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_0LE1LG_1LA0LG_1LF1RB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1RD_0RE1RG_1RA0RG_1RF1LB_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_19 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1RD_0LE1LD_1LF0LG_1RB1RB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1LD_0RE1RD_1RF0RG_1LB1LB_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_20 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LB_1LE1RC_0LF0RF_1RD1LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RB_1RE1LC_0RF0LF_1LD1RG_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_21 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0RA_0RE0RE_1RF0RG_1LG0LF_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0LA_0LE0LE_1LF0LG_1RG0RF_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5387_22 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RB_0RF1LE_0LG1LA_1RC1RD_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LB_0LF1RE_0RG1RA_1LC1LD_1RD0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_23 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LG_0LE1RB_0LF1LE_1RA0LB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0RG_0RE1LB_0RF1RE_1LA0RB_1LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5387_24 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_1RB0LE_0RF0LF_1LA0LB_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_1LB0RE_0LF0RF_1RA0RB_0RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
