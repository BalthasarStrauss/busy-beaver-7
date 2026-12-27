(* CTL7D_3265.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3265) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LD1LA_0RD1RE_1RF1RB_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RD1RA_0LD1LE_1LF1LB_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LB_1LA1RE_1LF0RD_---1LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RB_1RA1LE_1RF0LD_---1RG_0RF1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LA0LB_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RA0RB_1LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0LD_0RB0LC_0RF1LF_1RA1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LE0RD_0LB0RC_0LF1RF_1LA1RA_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1LE1RD_0RB1LA_1RD---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1RE1LD_0LB1RA_1LD---_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_0RB1LA_0LC0RD_1RC0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_0LB1RA_0RC0LD_1LC0RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_06 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LD0LB_1RE1RA_---0RF_1RD1RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1RD0RB_1LE1LA_---0LF_1LD1LG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_07 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LE_1LE0RF_0LF1LC_0RC0LA_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RE_1RE0LF_0RF1RC_0LC0RA_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_08 : ~halts (TM_from_str "1RB0LG_1RC0LB_1RD1LG_1RE---_1LF0RA_0LA0RC_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1LD1RG_1LE---_1RF0LA_0RA0LC_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3265_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_1LB1LE_0LC1LD_---0RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_1RB1RE_0RC1RD_---0LG_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_10 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB---_0RF1RE_1RD1LG_1RG1RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB---_0LF1LE_1LD1RG_1LG1LA_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_11 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD---_1LA0LG_1RF0RA_1RD0RG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD---_1RA0RG_1LF0LA_1LD0LG_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_12 : ~halts (TM_from_str "1RB0LG_1RC1LA_1RD0LD_0RE1LD_1RF0LC_1LG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RA_1LD0RD_0LE1RD_1LF0RC_1RG1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_13 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_---1LE_0RF1LE_0LD1LA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_---1RE_0LF1RE_0RD1RA_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_14 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_0RG1LE_---0LF_0LD0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_0LG1RE_---0RF_0RD0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_15 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_0LA1LB_1LD0RF_1LG1RB_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD---_0RA1RB_1RD0LF_1RG1LB_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_16 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1LA_0RE---_1LA0RA_1LG0LC_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD1RA_0LE---_1RA0LA_1RG0RC_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_17 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1RB_0LE0LD_1LA0RC_1LE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1LB_0RE0RD_1RA0LC_1RE0LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_18 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1RF---_1RA1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1LF---_1LA1RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_19 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1LG_0LC0LG_1LA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1RG_0RC0RG_1RA0RE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_20 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RF_1LF0LG_1RB0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LF_1RF0RG_1LB0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_21 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0LD_1RE0LC_1RB0RD_1RA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD0RD_1LE0RC_1LB0LD_1LA0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_22 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1LF_1RE1LB_0RG0RD_0LB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RC_1RD1RF_1LE1RB_0LG0LD_0RB1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3265_23 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD0RF_1LB0LE_0LA1LD_1RC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1LD0LF_1RB0RE_0RA1RD_1LC1LG_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3265_24 : ~halts (TM_from_str "1RB0RA_1RC0RB_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LB_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
