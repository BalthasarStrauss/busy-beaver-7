(* CTL7D_812.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 812) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_812_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_1RE0LD_0RF0LB_0LC1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LB_1LE0RD_0LF0RB_0RC1LD_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_01 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RD_0LB1LE_0LA1RF_---0LC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LD_0RB1RE_0RA1LF_---0RC_0LF0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_812_02 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RE_1RD0LE_1RA0LF_0LD0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LE_1LD0RE_1LA0RF_0RD0RB_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_812_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LE_0LF1LC_0LC1RB_1LB0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1RE_0RF1RC_0RC1LB_1RB0RB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_04 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RE_---0LE_1LF0LF_1LG0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LE_---0RE_1RF0RF_1RG0RC_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_1LE0LD_1LB0LC_0RD0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LF_1RE0RD_1RB0RC_0LD0LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_0RE0LB_1RF1RA_1LC0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RF_0LE0RB_1LF1LA_1RC0RC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_0RE0LB_1RF1RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RF_0LE0RB_1LF1LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_0RE1LF_1LC1RA_1LA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RF_0LE1RF_1RC1LA_1RA0RC_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_0RE1LF_1LC1RA_1LA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RF_0LE1RF_1RC1LA_1RA0RC_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LD_1LE0RF_1RB0LF_1LE0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1RD_1RE0LF_1LB0RF_1RE0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_11 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RC_1LE0RF_1RB0LF_1LE0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LC_1RE0LF_1LB0RF_1RE0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_12 : ~halts (TM_from_str "1RB0RG_1RC0RB_0LD0LG_1LD1LE_1RD0LF_1RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_0RD0RG_1RD1RE_1LD0RF_1LA1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_13 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD1LE_0LC1LF_0LF0LD_1RA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD1RE_0RC1RF_0RF0RD_1LA0LF_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_812_14 : ~halts (TM_from_str "1RB0RG_1RC0RC_0LD0LF_0RA1LE_1LC1LF_1RA1LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_0RD0RF_0LA1RE_1RC1RF_1LA1RD_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_15 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RE_1LE0LD_0LF1LE_1RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LE_1RE0RD_0RF1RE_1LA1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_16 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_17 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD---_1LF1LE_1RA1LD_1RB0LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_0RD---_1RF1RE_1LA1RD_1LB0RD_0LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_18 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD0RC_0LE1LD_1RF0LE_1RA1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_0RD0LC_0RE1RD_1LF0RE_1LA1RF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_19 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD1LC_1RF0LE_1LB0RE_0RA1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_0RD1RC_1LF0RE_1RB0LE_0LA1LB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_20 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD---_1LF1LE_1RA0LD_0LB0RE_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD---_1RF1RE_1LA0RD_0RB0LE_1LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_21 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0LA_1RA0LE_1RA0LF_1RD1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0RA_1LA0RE_1LA0RF_1LD1RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_22 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0LC_1RF1RE_---1LC_1RA0RA_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0RC_1LF1LE_---1RC_1LA0LA_0LF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_812_23 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0LE_1RF0LC_0LF1LC_1RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0RE_1LF0RC_0RF1RC_1LA0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_812_24 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RA_1RC0LE_0LF0LD_1LD1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0LA_1LC0RE_0RF0RD_1RD1LA_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
