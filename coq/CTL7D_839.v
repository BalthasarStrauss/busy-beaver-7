(* CTL7D_839.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 839) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_00 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1RF0LE_1LB0LD_1LB0LB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1LF0RE_1RB0RD_1RB0RB_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_01 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RC_0LF1LE_1LG1LA_0RB0LD_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LC_0RF1RE_1RG1RA_0LB0RD_1LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_02 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RC_0LF1LE_1LG1LA_0RG0LD_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LC_0RF1RE_1RG1RA_0LG0RD_1LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_03 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_04 : ~halts (TM_from_str "1RB---_1RC1RE_0RD1RG_1LE1RB_1LF0RB_1RC1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0LD1LG_1RE1LB_1RF0LB_1LC1RF_1LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_05 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_0RF0LC_1RG0LD_0RA1LE_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_0LF0RC_1LG0RD_0LA1RE_0LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_06 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0LF0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0RF0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_07 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LE_1RG0LC_1RB1LC_1RA0RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1RE_1LG0RC_1LB1RC_1LA0LG_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_08 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RD_1RB1LE_0LA1LF_1LE0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LD_1LB1RE_0RA1RF_1RE0RG_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_09 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_1LB0LC_0LC0RA_1RG0RF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_1RB0RC_0RC0LA_1LG0LF_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_11 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_12 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LD1LA_1LE0RG_1RD1LF_---1LD_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_1RD1RA_1RE0LG_1LD1RF_---1RD_0RA0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_13 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LC1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_14 : ~halts (TM_from_str "1RB0LA_0RC0RF_1RD1LA_1RE1RA_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1LD1RA_1LE1LA_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_15 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD1RE_1LA0LF_1LD0RA_1LD1RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD1LE_1RA0RF_1RD0LA_1RD1LC_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_16 : ~halts (TM_from_str "1RB0LA_0RC1LE_0RD---_1LE0LG_0LF0RF_1LD1RA_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_0LD---_1RE0RG_0RF0LF_1RD1LA_1LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_17 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RE_1LA1RB_0RF0RG_1LA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_0RD1LE_1RA1LB_0LF0LG_1RA1RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_18 : ~halts (TM_from_str "1RB0LA_0RC1RC_1RD1RF_1LE1RB_1LA1LE_1RG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1LD1LF_1RE1LB_1RA1RE_1LG1LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_19 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1LA_0LC0LE_1RF1LF_---1RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1RA_0RC0RE_1LF1RF_---1LG_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_839_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RC_1LA0RE_1RB1RF_1RE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LC_1RA0LE_1LB1LF_1LE0RG_---1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_839_21 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0RE_0RE1RG_1LF1RC_0LA1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD0LE_0LE1LG_1RF1LC_0RA1RC_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_22 : ~halts (TM_from_str "1RB0LA_1LC0LB_0RE0LD_1LB0LG_0RA1RF_1RE0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_0LE0RD_1RB0RG_0LA1LF_1LE0LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_839_23 : ~halts (TM_from_str "1RB0LA_1LC0LC_---0RD_1LB1RE_1RF1RD_1LG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_---0LD_1RB1LE_1LF1LD_1RG1LA_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_839_24 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LE0LD_0LC1RD_1RE0RF_0RG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RE0RD_0RC1LD_1LE0LF_0LG0LC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
