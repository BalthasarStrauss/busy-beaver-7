(* CTL7D_3354.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3354) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1LB_0LE0RB_1RF0LC_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1RB_0RE0LB_1LF0RC_0LA1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1LC_1RE0LF_1RA---_1RD0RG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1RC_1LE0RF_1LA---_1LD0LG_0RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_02 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD0LB_1RE0RC_1RA0LC_0LG0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_1LD0RB_1LE0LC_1LA0RC_0RG0LD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_03 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1LF1LE_0RF0LD_1RG0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LF_1RF1RE_0LF0RD_1LG0RE_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_04 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0RE1RD_1LF1RE_0LC1LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1RC_0LE1LD_1RF1LE_0RC1RG_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_05 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1LD_1LB1RE_1LA0RB_0LG1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD1RD_1RB1LE_1RA0LB_0RG1RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1LF0RE_1RD1RG_1LA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_1RF0LE_1LD1LG_1RA0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_0LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3354_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LG_0LA1LE_1LC1LA_1RA1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RG_0RA1RE_1RC1RA_1LA1RD_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_09 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1LC_1LA1RC_0RB1LA_1LD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1RC_1RA1LC_0LB1RA_1RD0RG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1LE_1RE---_1LA1LC_1LE0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1RE_1LE---_1RA1RC_1RE0RG_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_1LE1LD_0RB0RD_1LD1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LG_1RE1RD_0LB0LD_1RD1RA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_12 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1LA_1RE1LA_1LF0RD_1LA1LF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---1RA_1LE1RA_1RF0LD_1RA1RF_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_13 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LE0RD_1LE---_1LF1LA_1RB1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0RE0LD_1RE---_1RF1RA_1LB1LG_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_14 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RF0RD_0LE1RG_1RC---_1LB0RA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_1LF0LD_0RE1LG_1LC---_1RB0LA_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_15 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0LE1RA_---0RF_0RA1RC_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LD1RA_0RE1LA_---0LF_0LA1LC_1LG1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_16 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RG0RD_1LE---_1LF1LF_0RG0LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LG0LD_1RE---_1RF1RF_0LG0RE_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_17 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RF1LA_0RE---_0RC0RF_1LG1RF_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0LF1RA_0LE---_0LC0LF_1RG1LF_0RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_18 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD1LC_1RE1RA_---1RF_0RB1RF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RD1RC_1LE1LA_---1LF_0LB1LF_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_19 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1RC_1LF0LE_1RA0RC_0LA0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RD1LC_1RF0RE_1LA0LC_0RA0RD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_20 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_1LE0LF_0LF0LD_1RB1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_1RE0RF_0RF0RD_1LB1RD_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_21 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1RA_1LE0RG_0LA0LD_---0RE_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1LA_1RE0LG_0RA0RD_---0LE_0RB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_22 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RE_1RE1LG_0RF---_1RG0LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LE_1LE1RG_0LF---_1LG0RA_1RA0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3354_23 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RG_1LE1LD_1LF0LC_1RE---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LG_1RE1RD_1RF0RC_1LE---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3354_24 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RF_0LE---_1LA0LB_0RA0RD_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LF_0RE---_1RA0RB_0LA0LD_0RE1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
