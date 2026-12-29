(* CTL7D_6912.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6912) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_00 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LD0LC_0LE0RE_1RF0RA_1RD0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1RD0RC_0RE0LE_1LF0LA_1LD0LC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_01 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1RD_1LF0RE_1RD0LB_1LA1LF_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---1LD_1RF0LE_1LD0RB_1RA1RF_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_02 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LE1LD_1LB1LG_1RA0LF_---0LB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RE1RD_1RB1RG_1LA0RF_---0RB_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6912_03 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE1RD_1LC0RD_0RE1LA_0LC1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0RE1LD_1RC0LD_0LE1RA_0RC1RF_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_04 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LB1LD_0RE0LC_---0RB_1RG0RA_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RB1RD_0LE0RC_---0LB_1LG0LA_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_05 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD1LF_0LE1LD_1RF---_1RB0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD1RF_0RE1RD_1LF---_1LB0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_06 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1LF_1RE0LB_1LB0RC_0LA0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1RF_1LE0RB_1RB0LC_0RA0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_07 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD0LF_0LE0RE_1LF0LG_1RB0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD0RF_0RE0LE_1RF0RG_1LB0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_08 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0LF_---0LE_1RF1RB_1LA1RE_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0RF_---0RE_1LF1LB_1RA1LE_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_09 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD---_1RE0LF_1LF0RE_1RD1LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD---_1LE0RF_1RF0LE_1LD1RA_0RE0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6912_10 : ~halts (TM_from_str "1RB1RA_0LC---_1LD1RC_0RA0LE_1RF1LE_1RG0LD_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC---_1RD1LC_0LA0RE_1LF1RE_1LG0RD_0LC0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6912_11 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LE1LD_1LA0LC_0LD0LF_1LC0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0RE1RD_1RA0RC_0RD0RF_1RC0RG_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6912_12 : ~halts (TM_from_str "1RB1RA_0LC0RF_0LE0RD_1LB1RG_1LA1RB_1RD1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_0RE0LD_1RB1LG_1RA1LB_1LD1LE_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_13 : ~halts (TM_from_str "1RB1RA_0LC1RE_0RD0LB_1RA---_1LC0RF_0RG0RA_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_0LD0RB_1LA---_1RC0LF_0LG0LA_0LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_14 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RD0LB_1LE---_0RG0RA_1LC0RE_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_1LD0RB_1RE---_0LG0LA_1RC0LE_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_15 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD0LF_1RE1LF_1LF0RG_0LD1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1LD0RF_1LE1RF_1RF0LG_0RD1RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_16 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD0LF_1RE1LF_1RF0RG_0LD1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1LD0RF_1LE1RF_1LF0LG_0RD1RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_17 : ~halts (TM_from_str "1RB1RA_1LB0LC_0LD1RD_0RE0RA_1RF0RG_1RA---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0RC_0RD1LD_0LE0LA_1LF0LG_1LA---_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_18 : ~halts (TM_from_str "1RB1RA_1LB0LC_1RD1RE_1RA0LE_0RF0LG_---0RG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0RC_1LD1LE_1LA0RE_0LF0RG_---0LG_0LB1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_19 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LG0RE_---0RF_0RB0LD_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RG0LE_---0LF_0LB0RD_0RC1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_20 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0RE0LC_---0RF_0RB0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0LE0RC_---0LF_0LB0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_21 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_1LG0RE_---0RF_0RB0LG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_1RG0LE_---0LF_0LB0RG_0RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_22 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD1RF_0RB0LE_0LD1RF_1RA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD1LF_0LB0RE_0RD1LF_1LA0LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_23 : ~halts (TM_from_str "1RB1RA_1LB1RC_1RD0RB_1RE1RF_0RF0LE_1LG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1LC_1LD0LB_1LE1LF_0LF0RE_1RG1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6912_24 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LG0LD_1RE1LD_1RD0RB_0RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1RG0RD_1LE1RD_1LD0LB_0LA1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
