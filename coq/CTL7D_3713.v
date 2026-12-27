(* CTL7D_3713.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3713) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_00 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LB_1RE0RC_0RB0RC_1LG0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RB_1LE0LC_0LB0LC_1RG0LC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_01 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD0RD_1RE0LE_1RF0LG_1LA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LB_0RD0LD_1LE0RE_1LF0RG_1RA0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_1RB1RE_---1RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_1LB1LE_---1LG_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_1RF1LE_0RB1RE_---0LG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_1LF1RE_0LB1LE_---0RG_1LC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_0RG1RE_0RB1LF_0LA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_0LG1LE_0LB1RF_0RA1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_0RE---_1LF0RA_1LG0RF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RF_0LE---_1RF0LA_1RG0LF_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_06 : ~halts (TM_from_str "1RB1LC_0LC0LD_1LE1LA_---0LE_1RF1LB_0RG1RF_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RD_1RE1RA_---0RE_1LF1RB_0LG1LF_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3713_07 : ~halts (TM_from_str "1RB1LC_0LC0RD_0RD1LA_1RE1LE_0LA1RF_0RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0LD1RA_1LE1RE_0RA1LF_0LG0RB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_08 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LA1LB_1RE1RB_1LG1RF_1RG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RA1RB_1LE1LB_1RG1LF_1LG---_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_09 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LA1LD_0LC0LA_0RB1RF_0RA0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RA1RD_0RC0RA_0LB1LF_0LA0LG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_10 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LF1LD_1LA1LG_1RD0RB_0LD1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RF1RD_1RA1RG_1LD0LB_0RD1RB_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_11 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD1LC_1LE1RB_---0LF_0LA1LB_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD1RC_1RE1LB_---0RF_0RA1RB_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3713_12 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE0LF_0LD1RB_1LA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_0LD0RF_1RE0RF_0RD1LB_1RA1RG_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3713_13 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD0LC_0RE1RF_1RF---_1RG0RG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD0RC_0LE1LF_1LF---_1LG0LG_1RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3713_14 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RG_0LE1RF_0RA1LE_0LE1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LG_0RE1LF_0LA1RE_0RE1RA_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_15 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RC_1RA1LE_1LA0LD_1RG0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LC_1LA1RE_1RA0RD_1LG0LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_16 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD0LG_1RE---_1LF0LE_0LG1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD0RG_1LE---_1RF0RE_0RG1RB_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_17 : ~halts (TM_from_str "1RB1LC_0RC1LF_0RD1LC_1LE0LA_1LA0LF_---1LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_0LD1RC_1RE0RA_1RA0RF_---1RG_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_18 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LA_0LE---_1LA1LE_1RD0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RA_0RE---_1RA1RE_1LD0LG_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_19 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_1RF1RF_1LA1RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_1LF1LF_1RA1LD_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_20 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_0RA1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_0LA1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_21 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0RG_1LF0RE_0LC0RF_1LC1LF_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0LG_1RF0LE_0RC0LF_1RC1RF_0RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3713_22 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_0RA1LE_1RF1LF_1RG0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA0RA_0LA1RE_1LF1RF_1LG0LE_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_23 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LE_1LE1RF_1RB0LD_1LA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RE_1RE1LF_1LB0RD_1RA1LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3713_24 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_1RB1RA_1RB1LE_---0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_1LB1LA_1LB1RE_---0RG_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
