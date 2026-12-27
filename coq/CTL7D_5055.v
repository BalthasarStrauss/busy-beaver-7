(* CTL7D_5055.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5055) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_1RC0LA_1RF1LB_0RA1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_1LC0RA_1LF1RB_0LA1LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5055_01 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0LB_1LE1LF_---0LA_1LB0RA_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD0RB_1RE1RF_---0RA_1RB0LA_0LB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_02 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RD1RC_1LB1RF_1RC0LB_0RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RE_1LD1LC_1RB1LF_1LC0RB_0LF1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_03 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LA1RD_0RE---_1RF0LG_1RC1RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1RA1LD_0LE---_1LF0RG_1LC1LA_1RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_04 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LA0RD_1LB1RG_---1LF_1RE0LA_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RA0LD_1RB1LG_---1RF_1LE0RA_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_05 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1RD_1LE1RD_1LG1LA_0RD0LC_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_---1LD_1RE1LD_1RG1RA_0LD0RC_0LB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_06 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1LC_0RA1LF_1RD1LF_---0LA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RD1RC_0LA1RF_1LD1RF_---0RA_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LF_0RE1LE_1RF1RA_1LG1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RF_0LE1RE_1LF1LA_1RG1RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_08 : ~halts (TM_from_str "1RB0LE_0RC0LF_0RD1RA_0LE0RB_1LA1LG_1LD1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_0LD1LA_0RE0LB_1RA1RG_1RD1RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_09 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LA_1LE0RE_1LA0LF_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RA_1RE0LE_1RA0RF_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RA_1RE0RG_1LA0LF_1RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1LA_1LE0LG_1RA0RF_1LG0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_0RD1RG_1LA---_1LF1RE_0LA0LD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_0LD1LG_1RA---_1RF1LE_0RA0RD_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC1RD_---1LA_1LA0LA_1RB1RG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RC1LD_---1RA_1RA0RA_1LB1LG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_13 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RF_1LA1LD_1LD1LA_0RG1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1LD1LF_1RA1RD_1RD1RA_0LG1LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_14 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD1RF_1LA1LD_1LD1LA_0RG1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD1LF_1RA1RD_1RD1RA_0LG1LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_15 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1LF_1LB---_1LB1LE_0RG1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1RF_1RB---_1RB1RE_0LG1LG_0LA1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_16 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RF_1LB---_1LB1LE_0RG1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LF_1RB---_1RB1RE_0LG1LG_0LA1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_17 : ~halts (TM_from_str "1RB0LE_0RC1RC_0RD0RG_1LE1RA_0LF1LA_1LA0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_0LD0LG_1RE1LA_0RF1RA_1RA0LD_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_18 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RF_1LA1LD_1LD1LA_0RG1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD1LF_1RA1RD_1RD1RA_0LG1LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_19 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1LC_1RC0RB_0LG1LF_0RC1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1RC_1LC0LB_0RG1RF_0LC1RD_---1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5055_20 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD1RD_1LE1RG_1LA1LE_0LA0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD1LD_1RE1LG_1RA1RE_0RA0LB_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_21 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RD_0LA0RG_1LA1LD_0LE---_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LD_0RA0LG_1RA1RD_0RE---_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_22 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LA_1LE0LB_0LB0LF_1LD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RA_1RE0RB_0RB0RF_1RD1RC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_23 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RF_1LE1LB_1RD0LA_0RD0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LF_1RE1RB_1LD0RA_0LD0LB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5055_24 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RD1LA_0RE0RD_1RA1RF_0RG---_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LD1RA_0LE0LD_1LA1LF_0LG---_0LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
