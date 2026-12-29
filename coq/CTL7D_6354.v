(* CTL7D_6354.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6354) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_00 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA---_0LD1RA_1RG0RF_0RB0RE_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA---_0RD1LA_1LG0LF_0LB0LE_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_01 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LC1LD_1LE0RB_1RA1LF_0LA0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RC1RD_1RE0LB_1LA1RF_0RA0RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LC1LD_0LE0RB_0RB1LF_0LA0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RC1RD_0RE0LB_0LB1RF_0RA0RG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_1LD1LE_0LB0LG_0LA0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_1RD1RE_0RB0RG_0RA0RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6354_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RD_1LA---_0RF0LA_0LG0RA_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LD_1RA---_0LF0RA_0RG0LA_1RE1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_05 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RG0RD_0RE0LB_0LF0RC_1RC---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LG0LD_0LE0RB_0RF0LC_1LC---_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RE0LD_0RC0LC_1RA0LF_1RE1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LE0RD_0LC0RC_1LA0RF_1LE1RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_07 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0RB_1LE---_0LE1RA_1RA1LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0LB_1RE---_0RE1LA_1LA1RG_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_08 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD1RB_0LE1RB_1LF---_0LB0RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD1LB_0RE1LB_1RF---_0RB0LF_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6354_09 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1LE_0RE---_1RF0RA_1LA0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1RE_0LE---_1LF0LA_1RA0RG_0LD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_10 : ~halts (TM_from_str "1RB0LF_1LC1LB_0RD0LC_1RE0RG_1LA1RA_0RD1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_0LD0RC_1LE0LG_1RA1LA_0LD1LD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_11 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1LD_0LB0RD_1LA1RC_---1LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE1RD_0RB0LD_1RA1LC_---1RG_1RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_12 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RG_0LE---_1LG1LA_0LF1RB_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD0LG_0RE---_1RG1RA_0RF1LB_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RC_0RE1LF_0RA1RC_0LF0LA_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LC_0LE1RF_0LA1LC_0RF0RA_0LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_14 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LB1RD_0LD1RE_0RF0RE_1LD1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1RB1LD_0RD1LE_0LF0LE_1RD1RB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE1LE_1RB0LF_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE1RE_1LB0RF_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_16 : ~halts (TM_from_str "1RB0RB_0RC0LF_0RD0RA_1LD0LE_1RB---_1LF0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RF_0LD0LA_1RD0RE_1LB---_1RF0RG_0RA1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_17 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LC1RA_0RG0RE_1RF0RD_1LD---_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RC1LA_0LG0LE_1LF0LD_1RD---_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_18 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LE1LD_1RD1RA_1LG1RD_1LE0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RE1RD_1LD1LA_1RG1LD_1RE0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_19 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RB_---1LA_1RB1LF_0RG0LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LB_---1RA_1LB1RF_0LG0RG_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_20 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LD0RG_1LD0LE_1LA0LD_0LC1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1RD0LG_1RD0RE_1RA0RD_0RC1LA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6354_21 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LD_0LC1LE_0RF1LA_---1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RD_0RC1RE_0LF1RA_---1LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6354_22 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LC1LE_0RF1LA_0LC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_0RC1RE_0LF1RA_0RC1LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_23 : ~halts (TM_from_str "1RB0RC_1RC1LC_1LD1RA_1LG0LE_1LG0RF_0RA---_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RC_1RD1LA_1RG0RE_1RG0LF_0LA---_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6354_24 : ~halts (TM_from_str "1RB0RD_0RC0LG_0RD---_1LD1LE_0LF1LG_1RA0LE_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RG_0LD---_1RD1RE_0RF1RG_1LA0RE_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
