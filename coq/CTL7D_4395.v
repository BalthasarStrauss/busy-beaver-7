(* CTL7D_4395.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4395) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_00 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD0RA_0LE0LF_1RE0LC_1LG0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD0LA_0RE0RF_1LE0RC_1RG0RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_01 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LD0RA_0LE0LF_1RE0LC_0LB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1RD0LA_0RE0RF_1LE0RC_0RB0RD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_02 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LD0RA_0LE0LG_1RF0LC_1RE---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1RD0LA_0RE0RG_1LF0RC_1LE---_0RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_03 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LD0RA_0LE0LG_1RF0LC_1RE---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1RD0LA_0RE0RG_1LF0RC_1LE---_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_04 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LD0RA_0LE0LF_1RE0LC_0LB0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_1RD0LA_0RE0RF_1LE0RC_0RB0RD_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_05 : ~halts (TM_from_str "1RB1RB_1LC0RA_0RF0LD_1LE1LG_1RF0LB_1LD1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_0LF0RD_1RE1RG_1LF0RB_1RD1LE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_06 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD0LF_0LE0RA_---1LC_0LG0LB_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD0RF_0RE0LA_---1RC_0RG0RB_1RB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4395_07 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LD0RC_1LE1RF_1LF0LC_1RB0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1RD0LC_1RE1LF_1RF0RC_1LB0RD_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4395_08 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0LA_0RE1LD_1RF0LG_0RG0RD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0RD0RA_0LE1RD_1LF0RG_0LG0LD_1RC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_09 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD1RF_0LE0LA_1RG1LB_1RE1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD1LF_0RE0RA_1LG1RB_1LE1LC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_10 : ~halts (TM_from_str "1RB1RC_0RC0LF_1RD0RF_1RE0RA_1LC0RB_1LE0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1LD0LF_1LE0LA_1RC0LB_1RE0RG_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_11 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD1RA_0RC1LE_1LF0LD_1LB0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD1LA_0LC1RE_1RF0RD_1RB0LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_12 : ~halts (TM_from_str "1RB1RD_1LC0LD_1LF0RD_1RG1LE_1LC0LF_1LD0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_1RF0LD_1LG1RE_1RC0RF_1RD0LA_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4395_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_0RD---_1LE0LB_1RA0LF_1LD1LF_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0LD---_1RE0RB_1LA0RF_1RD1RF_0LE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_0RD---_1LE0LB_1RA0LF_1LD1LF_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0LD---_1RE0RB_1LA0RF_1RD1RF_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4395_15 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RA1LD_1LC0LC_1LG0RB_1LE1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1LA1RD_1RC0RC_1RG0LB_1RE1LB_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_16 : ~halts (TM_from_str "1RB1RE_1RC0LE_0RD0RC_0RE---_0LF0LA_1LG1LA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_0LD0LC_0LE---_0RF0RA_1RG1RA_1RF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_17 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LA_1RE0LG_0RA0RF_1RC0RD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0RA_1LE0RG_0LA0LF_1LC0LD_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4395_18 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1LD_1RE1LF_1RC0RA_1RG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1RD_1LE1RF_1LC0LA_1LG1RC_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_19 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF0LD_1RE0LE_1RC0LD_0RB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF0RD_1LE0RE_1LC0RD_0LB1RG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE0LA_1RA1LF_1LC0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1RE0RA_1LA1RF_1RC0RG_---0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RF1LD_1RE0LG_0LB0LE_1LE0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LF1RD_1LE0RG_0RB0RE_1RE0LB_---1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_22 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RA0RC_0LA1LE_1RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1LA0LC_0RA1RE_1LG1LD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4395_23 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD---_0LB0LG_0RF0LE_1LD1RA_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD---_0RB0RG_0LF0RE_1RD1LA_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4395_24 : ~halts (TM_from_str "1RB1RG_0LC1LA_0RC1RD_1RE---_0RF0RG_1LG0LC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RA_0LC1LD_1LE---_0LF0LG_1RG0RC_1RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
