(* CTL7D_6655.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6655) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_00 : ~halts (TM_from_str "1RB0RD_1LC0LE_0RA0LD_1RE1LG_1LF1RC_0LB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_0LA0RD_1LE1RG_1RF1LC_0RB0RE_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_---0LD_1RE1LD_1RA0LF_1LG1LE_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_---0RD_1LE1RD_1LA0RF_1RG1RE_0LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_02 : ~halts (TM_from_str "1RB0RE_0LC---_0LF0LD_1LE0LB_1RF0RD_0RG0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RF0RD_1RE0RB_1LF0LD_0LG0LE_1RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_03 : ~halts (TM_from_str "1RB0RE_0LC---_0LG1RD_1RE0RA_0RF0LG_1RC0LD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RG1LD_1LE0LA_0LF0RG_1LC0RD_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_04 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RD1LC_1RF0LE_1RG1LD_---0RA_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1LD1RC_1LF0RE_1LG1RD_---0LA_1RC1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE1RG_1LA0LB_1RD---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1LE1LG_1RA0RB_1LD---_0LB1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_06 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RG_0LE1LD_0RF0LD_1RC0LG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LG_0RE1RD_0LF0RD_1LC0RG_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_07 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RG_1LA0LE_1LG0LF_1LG0RA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LG_1RA0RE_1RG0RF_1RG0LA_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_08 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0RA_0LA1LE_0LD1LF_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD0LA_0RA1RE_0RD1RF_1LG1RA_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6655_09 : ~halts (TM_from_str "1RB0RE_1RC1LG_0RD---_1RE0LA_1LF0LB_0LE0RA_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_0LD---_1LE0RA_1RF0RB_0RE0LA_0RD1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_10 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB0LG_0RF1LA_---0LF_1LC0RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_1RB0RG_0LF1RA_---0RF_1RC0LA_1RB0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6655_11 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_0RA1RB_0RF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RC_0LA1LB_0LF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6655_12 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_1RD1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_1LD1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6655_13 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_1RD1LB_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_1LD1RB_1RF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_14 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0RB_1LE1RG_0LB0LD_1RD---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0LB_1RE1LG_0RB0RD_1LD---_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_15 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LD_1LB1RG_---1RF_1RD0LD_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LE1RD_1RB1LG_---1LF_1LD0RD_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_16 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RB0RD_1RG0LE_1LF0LC_1RE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LB0LD_1LG0RE_1RF0RC_1LE0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_17 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1LC_0RE0LC_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1RC_0LE0RC_1RF1LE_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6655_18 : ~halts (TM_from_str "1RB0RF_1LC1RE_---1LD_1LE1LB_0RA1LG_0LE1RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_---1RD_1RE1RB_0LA1RG_0RE1LA_0RE0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_19 : ~halts (TM_from_str "1RB0RF_1RC---_1LC0LD_1LE0LD_1RA1LG_1RE0RE_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RC0RD_1RE0RD_1LA1RG_1LE0LE_1RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_20 : ~halts (TM_from_str "1RB0RF_1RC---_1LC0LD_1LE0LD_1RA1LG_1RE0RE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RC0RD_1RE0RD_1LA1RG_1LE0LE_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6655_21 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0RE_0LF0LC_1RA0LG_0RB0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0LE_0RF0RC_1LA0RG_0LB0RF_1RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_22 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD1LA_1RE0RB_1LF0RG_1LC0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD1RA_1LE0LB_1RF0LG_1RC0RF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_23 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0RD_0LB0LE_1LD1RF_0RA0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0LD_0RB0RE_1RD1LF_0LA0LC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6655_24 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LC1LD_1LF1RE_0RA0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE1RD_0RC1RD_1RF1LE_0LA0LB_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
