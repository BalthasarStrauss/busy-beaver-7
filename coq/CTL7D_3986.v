(* CTL7D_3986.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3986) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_00 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_01 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3986_02 : ~halts (TM_from_str "1RB0LA_0RC1LD_1RD1RE_0LE0RB_0LG1RF_1LA1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1LD1LE_0RE0LB_0RG1LF_1RA1LA_---1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD0RG_1LE---_0LF1LF_1LA1LE_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD0LG_1RE---_0RF1RF_1RA1RE_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LD0LD_1RE0LE_0RB0LF_1LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RD0RD_1LE0RE_0LB0RF_1RA0RG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3986_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_0RE---_1RF0LC_1RG0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_0LE---_1LF0RC_1LG0RF_0LA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3986_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_1LB0RA_1RF0LG_1LE1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_1RB0LA_1LF0RG_1RE1LB_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0RB1RG_1LF1RE_---0RD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0LB1LG_1RF1LE_---0LD_1RC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_08 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE1RD_1LF1RC_1LB1RA_0RG0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE1LD_1RF1LC_1RB1LA_0LG0RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_09 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RD0LC_0LE0RB_1RA1RF_1LG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LD0RC_0RE0LB_1LA1LF_1RG---_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3986_10 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LE_1RE1LF_1RF0RG_1LA0RC_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0RE_1LE1RF_1LF0LG_1RA0LC_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0LE_0LF1LE_1RA0RF_0RG0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0RE_0RF1RE_1LA0LF_0LG0RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA0RE_0LC1LF_0LD1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA0LE_0RC1RF_0RD1LB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_13 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LB0RF_1RB1LE_1LF0LA_1RG0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RB0LF_1LB1RE_1RF0RA_1LG0RE_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3986_14 : ~halts (TM_from_str "1RB0LA_1RC0RD_1RD1RD_1LE0RF_1RF1LE_0RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1LD1LD_1RE0LF_1LF1RE_0LG0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_15 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RA_1LB1LE_0LD0LD_0RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LA_1RB1RE_0RD0RD_0LG1LC_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_16 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1LF_0LE1LF_1RA1LE_1LB1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1RF_0RE1RF_1LA1RE_1RB1LF_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_17 : ~halts (TM_from_str "1RB0LA_1RC1RE_0LD0RB_---1LA_1LE0RF_1RA1LG_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_0RD0LB_---1RA_1RE0LF_1LA1RG_0RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_18 : ~halts (TM_from_str "1RB0LA_1RC1RE_0LD0RF_0LE0RD_1LA---_1RG1RC_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_0RD0LF_0RE0LD_1RA---_1LG1LC_0LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3986_19 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LC0RD_0RC0LE_1LA1RB_0RG---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RC0LD_0LC0RE_1RA1LB_0LG---_1LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_20 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD---_1LE0RG_1RA0LF_1RB0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD---_1RE0LG_1LA0RF_1LB0RE_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_21 : ~halts (TM_from_str "1RB0LB_0LC---_1RE1LD_0LC0RA_0RF1LD_1RG1RE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_1LE1RD_0RC0LA_0LF1RD_1LG1LE_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_22 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LG1LD_1RD0LE_0RB1LA_0RE---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RG1RD_1LD0RE_0LB1RA_0LE---_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_23 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1LB_1RE---_1RB1LF_0RA1LE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RD1RB_1LE---_1LB1RF_0LA1RE_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3986_24 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RF_0LE0RC_1LB0LD_1RG---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LF_0RE0LC_1RB0RD_1LG---_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
