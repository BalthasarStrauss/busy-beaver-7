(* CTL7D_6660.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6660) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6660_00 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LB0RA_1LB1LE_0LD1LF_1LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LD_1RB0LA_1RB1RE_0RD1RF_1RE1RG_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_01 : ~halts (TM_from_str "1RB0RB_0LC0LE_0RF0RD_0LE1RG_1LF1LC_1RE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_0LF0LD_0RE1LG_1RF1RC_1LE0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_02 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RB1RD_0RE1LA_1LF0RG_1LC0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_1LB1LD_0LE1RA_1RF0LG_1RC0RB_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_03 : ~halts (TM_from_str "1RB0RB_1LC0RE_---1LD_1LE1RB_0RF0RG_0LD1RA_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_---1RD_1RE1LB_0LF0LG_0RD1LA_0RA1RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6660_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_1LC0LF_---0RA_0RA0LG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_1RC0RF_---0LA_0LA0RG_0LF0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_05 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD1RF_1LB1LE_1RA1LD_0RG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1LD1LF_1RB1RE_1LA1RD_0LG0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_06 : ~halts (TM_from_str "1RB0RB_1RC1LG_0LD0RG_0RE1LD_1RF1LC_---0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_0RD0LG_0LE1RD_1LF1RC_---0LA_1LF0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_07 : ~halts (TM_from_str "1RB0RC_0RC0LC_1RD1RA_1RE0LG_1LF---_0RB1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1LD1LA_1LE0RG_1RF---_0LB1RG_0RF1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_08 : ~halts (TM_from_str "1RB0RC_1LA---_0LE1RD_0RC1RG_1LF1RB_1LD0LF_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RE1LD_0LC1LG_1RF1LB_1RD0RF_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_09 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE1RG_0LB1RC_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE1LG_0RB1LC_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_10 : ~halts (TM_from_str "1RB0RC_1LC0LD_1LE1RD_1LB1LB_1RF0RG_---1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1RE1LD_1RB1RB_1LF0LG_---1LG_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LG1LD_1LE1LA_1RE0LD_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_0RG1RD_1RE1RA_1LE0RD_1LA0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_12 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD1RF_0LE1LF_1RA0LF_0LE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD1LF_0RE1RF_1LA0RF_0RE1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6660_13 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD1RA_0RE0LG_0LF1LE_1RE1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1LD1LA_0LE0RG_0RF1RE_1LE1RA_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_14 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RF_1LE0LA_0LF---_0RB1RG_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LF_1RE0RA_0RF---_0LB1LG_0RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_15 : ~halts (TM_from_str "1RB0RD_1RC0RB_0RD0RG_1LE0LA_0LF---_0RB0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_0LD0LG_1RE0RA_0RF---_0LB0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_16 : ~halts (TM_from_str "1RB0RE_1LC---_0LE0RD_0RG1LC_1LF0LD_1LD0RA_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RE0LD_0LG1RC_1RF0RD_1RD0LA_1LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6660_17 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0LD_1LE1LB_1RA1RF_0RG0RF_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LD0RD_1RE1RB_1LA1LF_0LG0LF_1RB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_18 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1LE1RB_1RF1RC_0RA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1RD_1RE1LB_1LF1LC_0LA0LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6660_19 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RA1LD_0LC1LD_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LA1RD_0RC1RD_1RF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6660_20 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RD_0RE0LE_1LF1LC_1RA1RG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LD_0LE0RE_1RF1RC_1LA1LG_0LC0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_21 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD0RG_1LE0LD_1RF1RB_1LE0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD0LG_1RE0RD_1LF1LB_1RE0RC_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_22 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0RB_1LE1RC_0LB0LD_1RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LA0LB_1RE1LC_0RB0RD_1LD1LG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_23 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RC0RD_1RE0LE_1LF1RG_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LC0LD_1LE0RE_1RF1LG_0RB0RE_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6660_24 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RG1LD_1LE1RA_0RD1LC_---0RG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0LG1RD_1RE1LA_0LD1RC_---0LG_0RA0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
