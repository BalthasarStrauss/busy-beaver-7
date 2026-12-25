(* CTL7D_712.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 712) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_712_00 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE0LD_1LB0LG_0RD0RA_1RA0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LE0RD_1RB0RG_0LD0LA_1LA0LB_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_712_01 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE0RD_1LB0LE_1LD1LA_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LE0LD_1RB0RE_1RD1RA_0LG1LA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_02 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD1LD_0RE0LG_1RA1LC_0RD1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0RD1RD_0LE0RG_1LA1RC_0LD1LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_712_03 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD0RD_0LF1LE_1LB---_0RG1RA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1RD0LD_0RF1RE_1RB---_0LG1LA_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_712_04 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RA1LD_0RE0LB_1LG0LB_0RD---_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1LA1RD_0LE0RB_1RG0RB_0LD---_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_05 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RD0LC_0LE---_1LA1LE_1RA1RG_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1LD0RC_0RE---_1RA1RE_1LA1LG_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_06 : ~halts (TM_from_str "1RB0RF_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA1RE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA1LE_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_07 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LE0LD_1LE0RA_1RA0LB_1RA0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RE0RD_1RE0LA_1LA0RB_1LA0LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_712_08 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RD0LB_---1RE_1RA0LG_0RB0RG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0LD0RB_---1LE_1LA0RG_0LB0LG_0LC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_09 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RD0LB_0RE1RC_0LF1RA_0LG---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0LD0RB_0LE1LC_0RF1LA_0RG---_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_10 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RD0LD_1LE1RD_0LF1LB_1RA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0LD0RD_1RE1LD_0RF1RB_1LA0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_11 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RF0LD_0LE0RB_1LC0LC_1LD1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0LF0RD_0RE0LB_1RC0RC_1RD1LA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_12 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LA1RD_0RB1LE_---0LF_1RD0LD_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RA1LD_0LB1RE_---0RF_1LD0RD_0LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_13 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LA1RD_0RB1LE_---0LF_1RG0LD_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RA1LD_0LB1RE_---0RF_1LG0RD_0LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_14 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LB_0RE---_0RB1RA_1LD1RE_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD0RB_0LE---_0LB1LA_1RD1LE_1RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_15 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LB_0RE1LF_1RA1LE_1LB0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD0RB_0LE1RF_1LA1RE_1RB0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_16 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LB_0RE1RD_1LF1RE_0LA0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD0RB_0LE1LD_1RF1LE_0RA0RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_17 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LE0LD_0LB0RB_0RA---_1LD1RA_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RE0RD_0RB0LB_0LA---_1RD1LA_0RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_18 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RB1LD_1RE1LB_---1RA_0LG1RE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1LB1RD_1LE1RB_---1LA_0RG1LE_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_19 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_---0RE_1LE1RA_0RC0RG_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1LD0RB_---0LE_1RE1LA_0LC0LG_1RB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1RD1LE_1LF0LC_1LA1RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1LD1RE_1RF0RC_1RA1LG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LB1LD_0LE1LD_0RA0LG_1RC1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RB1RD_0RE1RD_0LA0RG_1LC1LB_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LB_1LE1LD_0RB0LE_0RG1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RB_1RE1RD_0LB0RE_0LG1LE_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LC_0RE0LG_1RB1RC_1RE0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RC_0LE0RG_1LB1LC_1LE0RD_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_712_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LC_0RE0LG_1RB1RC_1RE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RC_0LE0RG_1LB1LC_1LE1LB_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
