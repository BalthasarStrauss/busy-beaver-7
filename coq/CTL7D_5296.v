(* CTL7D_5296.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5296) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_00 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA0RA_0LF0RA_1RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA0LA_0RF0LA_1LB1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_01 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA0RF_0LF0RA_1RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA0LF_0RF0LA_1LB1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_02 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LF1LD_0RE0LC_0RA1LB_0RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RF1RD_0LE0RC_0LA1RB_0LA0RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5296_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RG_1LD1RE_0RC1LF_1RA0LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LG_1RD1LE_0LC1RF_1LA0RA_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_04 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD1RA_0RE1LA_1LC1RG_1LB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD1LA_0LE1RA_1RC1LG_1RB0RD_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LA1LD_1RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RA1RD_1LB0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_0RE---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_0LE---_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_07 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RF_0LF0LE_0LA1LD_1RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LF_0RF0RE_0RA1RD_1LB0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_08 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_0LE1LD_0RA1RC_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_0RE1RD_0LA1LC_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_09 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RF_1LE1RB_0LA0LC_0RB0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LF_1RE1LB_0RA0RC_0LB0LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5296_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---1LE_0LD1LF_0RA0LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---1RE_0RD1RF_0LA0RG_0RF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_11 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LF1LD_0RE1LE_---1RF_1RA1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RF1RD_0LE1RE_---1LF_1LA1RG_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_12 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RC_1LF---_0LC0LE_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LC_1RF---_0RC0RE_------") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_13 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RG_1LF0RE_1RA1RD_0LA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD0LG_1RF0LE_1LA1LD_0RA0RD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_14 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LE_0RB1LF_---0LD_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RE_0LB1RF_---0RD_------") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_15 : ~halts (TM_from_str "1RB0RC_0LA0LC_0LD1LB_1LE1LD_1RF1RB_1RC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RC_0RD1RB_1RE1RD_1LF1LB_1LC1LG_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_16 : ~halts (TM_from_str "1RB0RC_0LB1LA_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1RA_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_17 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_0RA1LE_1RD0LD_0LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_0LA1RE_1LD0RD_0RB1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_18 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RC1LD_0RE0LG_---1RF_1RA0LE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0LC1RD_0LE0RG_---1LF_1LA0RE_1RB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_19 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD0LC_1LE1RF_0RF0LE_1RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD0RC_1RE1LF_0LF0RE_1LA1LF_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_20 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RD_1LE1RA_1LG0LF_0LE0RC_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LD_1RE1LA_1RG0RF_0RE0LC_0LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_21 : ~halts (TM_from_str "1RB0RD_0LC1LA_1RD0LD_1RE1LB_1RF0RA_1LC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RA_1LD0RD_1LE1RB_1LF0LA_1RC1LG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_22 : ~halts (TM_from_str "1RB0RD_1LC---_1RE1RA_1RC0LF_1LD0LA_0RE0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LE1LA_1LC0RF_1RD0RA_0LE0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_23 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RD1LB_1LF0RE_1LG0RA_0LD0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1LD1RB_1RF0LE_1RG0LA_0RD0RE_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5296_24 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE1LF_1RA1LB_0LB---_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE1RF_1LA1RB_0RB---_------") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
