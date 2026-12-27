(* CTL7D_4457.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4457) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_00 : ~halts (TM_from_str "1RB---_0LC0LE_1LA1RD_1LE0LG_1LG1RF_0RF0RD_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RA1LD_1RE0RG_1RG1LF_0LF0LD_0LB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_01 : ~halts (TM_from_str "1RB---_0LC0RE_1RD1LC_1LF0LE_1RA1RF_0RD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LD1RC_1RF0RE_1LA1LF_0LD0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_02 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1LD0LE_1LF0LD_0LA1LE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1RD0RE_1RF0RD_0RA1RE_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4457_03 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_1LE0RE_0RG0LC_1LC0LG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_1RE0LE_0LG0RC_1RC0RG_0RD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LC1LD_0RB1LF_1RA0LE_1LG0LF_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RC1RD_0LB1RF_1LA0RE_1RG0RF_0RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_05 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RG_1LE0RD_0LE1LF_1LA0LF_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0RD0LG_1RE0LD_0RE1RF_1RA0RF_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_06 : ~halts (TM_from_str "1RB---_1LC0LD_1LF1LA_1LA1RE_0RE0RB_0RG0LF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RF1RA_1RA1LE_0LE0LB_0LG0RF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_07 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0RD_0RG1LE_1LA1RF_0RF0LD_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD0LD_0LG1RE_1RA1LF_0LF0RD_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_08 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RB_0LC0LE_1RF1RB_1RG0RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1LB_0RC0RE_1LF1LB_1LG0LA_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_09 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1RD_1LF0RE_0LF0LG_0RB1LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1LD_1RF0LE_0RF0RG_0LB1RG_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1RD_1LG0RE_1LF0LC_0LF1RD_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1LD_1RG0LE_1RF0RC_0RF1LD_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4457_11 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0LF_0RE1RC_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LB0RF_0LE1LC_0RF1RG_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0LD_1LA1LG_0RE0RC_1LG1LA_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF0RD_1RA1RG_0LE0LC_1RG1RA_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LF_1RA0RG_0LD1LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0RF_1LA0LG_0RD1RE_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_14 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0RD_0RF0LC_1LA0RD_1LG0LE_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE0LD_0LF0RC_1RA0LD_1RG0RE_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_15 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0LF_0LD1LE_1LF0LE_1LA1RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0RF_0RD1RE_1RF0RE_1RA1LG_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_16 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RE1LE_0LA1RB_1RG1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LE1RE_0RA1LB_1LG1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_17 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RB_0LF0LE_0RB1LF_1RG0LD_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LB_0RF0RE_0LB1RF_1LG0RD_0LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_18 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LE_0LF0LC_0RD0RB_1LG0RA_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1RE_0RF0RC_0LD0LB_1RG0LA_0LF1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_19 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0LF_0RD1RE_1LC0LB_1LG---_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD0RF_0LD1LE_1RC0RB_1RG---_0LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_20 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RG0LD_1RE---_0RF1LA_0RF0LC_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LG0RD_1LE---_0LF1RA_0LF0RC_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_21 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_0LC0RF_0RF0RB_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_0RC0LF_0LF0LB_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4457_22 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LD_1LA---_0RE0RF_1LG0LC_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RD_1RA---_0LE0LF_1RG0RC_0RG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_23 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RD0LD_1LA1LD_0RF1RF_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LD0RD_1RA1RD_0LF1LF_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4457_24 : ~halts (TM_from_str "1RB0LC_0LA1LE_0LD1LC_0RE1LB_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RE_0RD1RC_0LE1RB_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
