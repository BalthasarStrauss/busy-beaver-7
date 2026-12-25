(* CTL7D_489.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 489) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RE_0LE0RF_1RF---_1LA0LA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LE_0RE0LF_1LF---_1RA0RA_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD1RE_1LA0LD_1RB0RB_---1LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD1LE_1RA0RD_1LB0LB_---1RG_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RC_1LB1RG_0RF0LB_---0LD_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD0LC_1RB1LG_0LF0RB_---0RD_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0LD_1LA1LE_1LC0RB_---1LG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0RD_1RA1RE_1RC0LB_---1RG_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_0LG0RE_1LF1RB_1LA0RD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_0RG0LE_1RF1LB_1RA0LD_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1LC_1RE0RF_1LF1RB_1LG1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1RC_1LE0LF_1RF1LB_1RG1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_06 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0RE_0RB0LE_1LC0LE_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0LE_0LB0RE_1RC0RE_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RA_1RE1RD_1LA0LD_0RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LA_1LE1LD_1RA0RD_0LB0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_08 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD---_1RE1RE_1RB1RF_1LG0RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD---_1LE1LE_1LB1LF_1RG0LD_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_09 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_1RA1LE_---0LF_1RD0LD_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD1RC_1LA1RE_---0RF_1LD0RD_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_10 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0LD_0RC0RE_1RF1LE_1RC1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0RD_0LC0LE_1LF1RE_1LC1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_11 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LA_1RF1RE_0LC1LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RA_1LF1LE_0RC1RE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_489_12 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RA0RD_0RE---_1RF1RC_1LA0RF_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_1LA0LD_0LE---_1LF1LC_1RA0LF_0RF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_13 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LD1RC_---1LE_1RF1LA_1RA0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1RD1LC_---1RE_1LF1RA_1LA0RF_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_489_14 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RD0LD_1LA1LD_0RC1RF_---0RE_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1LD0RD_1RA1RD_0LC1LF_---0LE_0RD1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_15 : ~halts (TM_from_str "1RB0LG_0LC1RA_1RE0RD_0RB---_1RF1LB_1LA0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LA_1LE0LD_0LB---_1LF1RB_1RA0LD_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_16 : ~halts (TM_from_str "1RB0LG_0LC1RB_---0RD_0RE1RE_1LF1LA_1LG1LB_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_---0LD_0LE1LE_1RF1RA_1RG1RB_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_17 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LF_1RE0RD_1LF0LE_1RB0LA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RF_1LE0LD_1RF0RE_1LB0RA_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_18 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RG_1LE1LC_0RF0LD_---1RA_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LG_1RE1RC_0LF0RD_---1LA_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_489_19 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD1LA_1RE---_0RF1LC_1LD1RB_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_0RD1RA_1LE---_0LF1RC_1RD1LB_1RC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_20 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0RC_1LE0LB_0LF---_1LA1RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0LC_1RE0RB_0RF---_1RA1LA_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_21 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1RA_1LE1RG_1LF1LD_0LA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD1LA_1RE1LG_1RF1RD_0RA0RE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_22 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD---_1LD0LE_1LA1LE_0LB0RE_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD---_1RD0RE_1RA1RE_0RB0LE_1LG1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_23 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LF_0RE---_1RF1RC_1LA0LC_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD0RF_0LE---_1LF1LC_1RA0RC_0RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_489_24 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LF_0RE---_1RF1RC_1LA0LC_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD0RF_0LE---_1LF1LC_1RA0RC_0RF1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
