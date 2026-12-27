(* CTL7D_5655.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5655) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA1LE_0LF0LG_0LC1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB0RD_1RA1RE_0RF0RG_0RC1LC_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_01 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_02 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LC_1RE0RG_0LA1LF_0LE1LA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0LD1RC_1LE0LG_0RA1RF_0RE1RA_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_03 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RB_1LG1RA_0RF0LF_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LB_1RG1LA_0LF0RF_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_1LG0LA_1LF0LD_1LB0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LB_1RG0RA_1RF0RD_1RB0LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_05 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0LF_---1LA_0LB0LD_1LG0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0RF_---1RA_0RB0RD_1RG0LG_1LF0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_06 : ~halts (TM_from_str "1RB1LF_0LC---_0LD1LD_0RE1RG_1LB1RF_1RD0RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_0RD1RD_0LE1LG_1RB1LF_1LD0LA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_07 : ~halts (TM_from_str "1RB1LF_0LC1RB_0LG1RD_1RE1LA_1LC0RB_---0LE_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_0RG1LD_1LE1RA_1RC0LB_---0RE_0LG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_08 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RC_1LE1RB_0RE0LA_0LG1LE_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LC_1RE1LB_0LE0RA_0RG1RE_1LF0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_09 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RC_1LE1RD_0LG1LA_1LC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LC_1RE1LD_0RG1RA_1RC0RE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_10 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD0LB_1RE1RC_1LF0RD_1LD1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_1LD0RB_1LE1LC_1RF0LD_1RD1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_11 : ~halts (TM_from_str "1RB1LF_1LC---_1LD0RC_1RE0LA_1LF1RC_1LB0LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RD0LC_1LE0RA_1RF1LC_1RB0RG_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_12 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RE1LD_1RE1LD_1LA0RD_1LG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LE1RD_1LE1RD_1RA0LD_1RG0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_13 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD1RB_0LG1LE_---1LA_0LC0LD_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD1LB_0RG1RE_---1RA_0RC0RD_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_14 : ~halts (TM_from_str "1RB1LF_1RC0LD_0LB0RE_---1LB_0RF1RE_1LG1LA_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_0RB0LE_---1RB_0LF1LE_1RG1RA_1LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5655_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LA_1LE0RG_0LE1RB_1LF1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RA_1RE0LG_0RE1LB_1RF1RE_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_16 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RE_0LD1RB_1RF0LF_0RB0LA_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LE_0RD1LB_1LF0RF_0LB0RA_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_17 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RF0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1RA_0RE0LE_0LF0RC_0LF0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_18 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA1LE_1LC1RA_0RG0LF_1RD0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA1RE_1RC1LA_0LG0RF_1LD0RC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5655_19 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA1RC_0LE0LB_0RB1LF_1RG1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA1LC_0RE0RB_0LB1RF_1LG1RD_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_20 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RB1LD_0RE1LF_0RF1RE_1RA0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1LB1RD_0LE1RF_0LF1LE_1LA0RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5655_21 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LE1LD_0LB0LD_1RA1RG_1RA1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RE1RD_0RB0RD_1LA1LG_1LA1LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_22 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD0RC_0RB0LA_1RF0LD_---1RC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_1RD0LC_0LB0RA_1LF0RD_---1LC_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_23 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LA0LD_0LE0RB_1RA---_0RD1RB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RA0RD_0RE0LB_1LA---_0LD1LB_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5655_24 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RA_1LB0LD_0RG0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD0LA_1RB0RD_0LG0RF_0RD1RG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
