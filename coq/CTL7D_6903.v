(* CTL7D_6903.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6903) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_00 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RA0LD_1LE0LE_0RA0LE_1LG---_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1LA0RD_1RE0RE_0LA0RE_1RG---_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6903_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0LB_1LE1LD_0RB0RC_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD0RB_1RE1RD_0LB0LC_0RF0LG_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_02 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD0RA_---1LE_0RB0LF_1LE0LC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1RD0LA_---1RE_0LB0RF_1RE0RC_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_03 : ~halts (TM_from_str "1RB0RB_1RC0RG_0LD0RA_1RE0RE_1LE0LF_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_0RD0LA_1LE0LE_1RE0RF_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_04 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LD_0LE0RE_1LA0LF_1LD0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RD_0RE0LE_1RA0RF_1RD0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_05 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD0RA_1LB0RE_0LC0LF_1LE---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD0LA_1RB0LE_0RC0RF_1RE---_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LF_1LG1LE_1LC1LF_0RA1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD0RF_1RG1RE_1RC1RF_0LA1RC_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6903_07 : ~halts (TM_from_str "1RB0RC_0LA1RA_0RD0LF_1LE1RE_1LF0RB_1LA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LA_0LD0RF_1RE1LE_1RF0LB_1RA1LG_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_08 : ~halts (TM_from_str "1RB0RC_0LC---_0RE1LD_0LC1LD_1RA1RF_0RE1RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0LE1RD_0RC1RD_1LA1LF_0LE1LG_1LC0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_09 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD0LD_1LA0RC_0RF0RG_1RA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD0RD_1RA0LC_0LF0LG_1LA1RD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_10 : ~halts (TM_from_str "1RB0RC_0RC1RB_0RD1RF_0RE0LE_1LE1LA_0RG0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_0LD1LF_0LE0RE_1RE1RA_0LG0RF_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_11 : ~halts (TM_from_str "1RB0RC_0RC1RB_0RD1RF_0RE0LG_1LE1LA_---0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_0LD1LF_0LE0RG_1RE1RA_---0RG_1RE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_12 : ~halts (TM_from_str "1RB0RC_1LA---_1RE1LD_0LC0LD_1LF0RG_0RG1RF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE1RD_0RC0RD_1RF0LG_0LG1LF_1LA0LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_13 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LA_1LD1LF_1RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RA_1RD1RF_1LA0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_14 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE0RD_---0LE_1LF1RG_0LB1RG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LE0LD_---0RE_1RF1LG_0RB1LG_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6903_15 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1RD_---1LE_1RF0LB_1RG0RA_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RE1LD_---1RE_1LF0RB_1LG0LA_0RF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_16 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LE0LG_1LB0LF_0RA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RE0RG_1RB0RF_0LA0RG_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6903_17 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LF0LD_1RE0LG_1RA0RA_0LE---_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RF0RD_1LE0RG_1LA0LA_0RE---_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6903_18 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0LA_1RG0LE_1RC1LF_0LD0RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0RA_1LG0RE_1LC1RF_0RD0LC_1LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_19 : ~halts (TM_from_str "1RB0RC_1RC0RA_0LD0RD_0RA1LE_1LF0LE_0LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_0RD0LD_0LA1RE_1RF0RE_0RD0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6903_20 : ~halts (TM_from_str "1RB0RC_1RC1RD_1LD1LC_0RG1LE_---0LF_0RA0LC_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LD_1RD1RC_0LG1RE_---0RF_0LA0RC_1LF1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6903_21 : ~halts (TM_from_str "1RB0RD_0LC0LB_0RF1RD_1LE1RA_0LA1LB_1RF0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RB_0LF1LD_1RE1LA_0RA1RB_1LF0LG_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_22 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LE0LD_1LC1LD_1RF1RB_1LC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LE_1RE0RD_1RC1RD_1LF1LB_1RC0LG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6903_23 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RF0LD_0RE0LD_0LB1RG_1RA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LF0RD_0LE0RD_0RB1LG_1LA0LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6903_24 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF0LD_0RE1RB_1LB---_0LG1LF_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF0RD_0LE1LB_1RB---_0RG1RF_1LG0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
