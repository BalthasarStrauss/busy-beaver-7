(* CTL7D_2640.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2640) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_00 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD1RE_0LB---_1RF0LB_0LA0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD1LE_0RB---_1LF0RB_0RA0LA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1LD_1LE1RA_---0LF_0LA1RD_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1RD_1RE1LA_---0RF_0RA1LD_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_02 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD1RF_1LD0LE_1LB1RE_0RA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD1LF_1RD0RE_1RB1LE_0LA---_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_03 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RA1LD_0LE---_1RF0RE_1LA0LE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_0LA1RD_0RE---_1LF0LE_1RA0RE_0RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_04 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RB0LD_1RE0RG_0RF---_1LG1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LB0RD_1LE0LG_0LF---_1RG1LD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_05 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RD0LB_1RE0RC_0RA0RF_1RA---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_1LD0RB_1LE0LC_0LA0LF_1LA---_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_06 : ~halts (TM_from_str "1RB0LG_1LC0LC_---1LD_1LE0LA_1RF1LG_1RB1RA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_---1RD_1RE0RA_1LF1RG_1LB1LA_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_07 : ~halts (TM_from_str "1RB0LG_1LC0LD_---1RD_1LE1LB_1RF1RG_1LE1RE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_---1LD_1RE1RB_1LF1LG_1RE1LE_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE1RD_---0RB_1LF0LB_1RC0LC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE1LD_---0LB_1RF0RB_1LC0RC_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG1RD_0RE0LE_0RC1RF_1RC---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG1LD_0LE0RE_0LC1LF_1LC---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1RD_---1RE_0LF1RB_1RG1LA_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1LD_---1LE_0RF1LB_1LG1RA_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2640_11 : ~halts (TM_from_str "1RB0LG_1LC0RG_---0LD_0LE1LB_1RF0LA_0RA1LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_---0RD_0RE1RB_1LF0RA_0LA1RC_1LF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_12 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD0LB_0RE0RC_0LA0RG_1LA---_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LD0RB_0LE0LC_0RA0LG_1RA---_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_13 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LA0RB_1LE0RC_1LA1LF_0LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0RA0LB_1RE0LC_1RA1RF_0RE0RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_14 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RD0LB_0RE0RC_0LF0RB_1LA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LD0RB_0LE0LC_0RF0LB_1RA1RF_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_15 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LD0LC_0RE0RG_---1RF_1RA0RE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RD0RC_0LE0LG_---1LF_1LA0LE_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_16 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1RC_1LC1LE_1RF1LA_---0RC_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1LC_1RC1RE_1LF1RA_---0LC_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_17 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_0LA1LE_1RA1LD_0RE0RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LB_0RA1RE_1LA1RD_0LE0LF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_18 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0LG_0LB1LE_0LG0LF_1LD---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0RG_0RB1RE_0RG0RF_1RD---_1RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RE_---1LE_0RA0LF_1LE1LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LE_---1RE_0LA0RF_1RE1RC_1RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD1RC_1LE0RE_1RD0LF_1LA---_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD1LC_1RE0LE_1LD0RF_1RA---_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_21 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB---_0LE0LD_1RF0LB_0RA1RG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB---_0RE0RD_1LF0RB_0LA1LG_0LE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2640_22 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RA_---0LE_1LA0LB_1RF0RB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LA_---0RE_1RA0RB_1LF0LB_1RE1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2640_23 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD1RA_---0LE_1LF0LB_0LG0LD_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RG_1RD1LA_---0RE_1RF0RB_0RG0RD_0LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2640_24 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0LF_1LE0RD_1LF---_1LA1LF_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0RF_1RE0LD_1RF---_1RA1RF_1RE1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
