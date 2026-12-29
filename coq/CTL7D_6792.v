(* CTL7D_6792.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6792) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_00 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD0RF_1LC1LE_1RB1RC_---0RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RA_1RD0LF_1RC1RE_1LB1LC_---0LG_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6792_01 : ~halts (TM_from_str "1RB1RE_1RC0LB_0RD0RA_1LD1LB_1RF1RB_0LC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0LD0LA_1RD1RB_1LF1LB_0RC0LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6792_02 : ~halts (TM_from_str "1RB1RE_1RC0LB_0RD0RA_1LD1LB_1RF1RB_1RB0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0LD0LA_1RD1RB_1LF1LB_1LB0LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_03 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RG_1LF1RA_0RC1RA_0RA0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LG_1RF1LA_0LC1LA_0LA0RB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_04 : ~halts (TM_from_str "1RB1RE_1RC0RE_1RD1LG_1LE0LF_1RA0LD_0RC1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1LD1RG_1RE0RF_1LA0RD_0LC1LF_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_05 : ~halts (TM_from_str "1RB1RE_1RC1RC_0LD1RG_1RA1LD_1RF0LE_1LB---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LC_0RD1LG_1LA1RD_1LF0RE_1RB---_0LC0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6792_06 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1RD_1LE0LG_0RA1LD_0RE1RC_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0LG1LD_1RE0RG_0LA1RD_0LE1LC_0RD1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_07 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE1LD_1LB1LG_0RF---_1RA0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE1RD_1RB1RG_0LF---_1LA0LA_0LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_08 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_1LE1LC_1RA1LF_0LG0RA_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_1RE1RC_1LA1RF_0RG0LA_0RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_09 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_1LE1LC_1RA1LF_0LG0RA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_1RE1RC_1LA1RF_0RG0LA_0LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_10 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RG_0LE0LB_0RA1LF_1RE0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LG_0RE0RB_0LA1RF_1LE0LB_0LF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_11 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LC1RD_1LB0LE_---1RA_1RG0LF_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RF_1RC1LD_1RB0RE_---1LA_1LG0RF_0LB1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6792_12 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RD1LA_1RF1RE_0RD---_0RG0RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LD1RA_1LF1LE_0LD---_0LG0LC_0LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_13 : ~halts (TM_from_str "1RB1RF_1LC0LE_---1LD_1LE1RG_1RF1LB_0RA1LB_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_---1RD_1RE1LG_1LF1RB_0LA1RB_0LD0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_14 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LB_1LE0LG_0RA---_1LB1RA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RB_1RE0RG_0LA---_1RB1LA_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_15 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD0LC_0LB0RE_---0RA_1LG0RF_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD0RC_0RB0LE_---0LA_1RG0LF_0LE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_16 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0LD_1LE1LB_0RA0RD_1RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0RD_1RE1RB_0LA0LD_1LG0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_17 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG0LD_1RE1LD_1LA0RB_1LD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RG0RD_1LE1RD_1RA0LB_1RD1LA_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_18 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG0LD_1RE1LD_1RA0RB_1LD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RG0RD_1LE1RD_1LA0LB_1RD1LA_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6792_19 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RD_0RA0LE_1LC0LC_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1LD_0LA0RE_1RC0RC_1LA1LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_20 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD---_0LE1LD_0RA1LD_0RA1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1LD---_0RE1RD_0LA1RD_0LA1LG_1LE0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_21 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0LA_1LE0LE_1RB0LD_0RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0RA_1RE0RE_1LB0RD_0LA0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_22 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD1LC_---1LE_0LG1LA_0RB0LD_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD1RC_---1RE_0RG1RA_0LB0RD_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_23 : ~halts (TM_from_str "1RB1RF_1RC1RD_0RD0RG_0LE0RF_1LF0LD_1RA1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_0LD0LG_0RE0LF_1RF0RD_1LA1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6792_24 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LF1LD_1RD1LE_0RG1LB_0RB---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RF1RD_1LD1RE_0LG1RB_0LB---_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
