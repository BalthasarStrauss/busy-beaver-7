(* CTL7D_5562.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5562) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB---_1LG0LD_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1RA_0LB1RA_1LB---_1RG0RD_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_0RD1LA_1RA1RA_0LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_0LD1RA_1LA1LA_0RE1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_0RD1LA_1LC1RA_0LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_0LD1RA_1RC1LA_0RE1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RE_0RB0LG_0LC1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LE_0LB0RG_0RC1RE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LE_0RF0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RE_0LF0RG_0RC0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_05 : ~halts (TM_from_str "1RB0LF_1LC1LD_---0RB_1LE0LE_0RF1LB_0RG1RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_---0LB_1RE0RE_0LF1RB_0LG1LG_1RA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5562_06 : ~halts (TM_from_str "1RB0LF_1RC0LB_0RD1RG_0LE1RF_1LB0RC_0RE0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_0LD1LG_0RE1LF_1RB0LC_0LE0LC_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_07 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD1RB_1LE1LD_0LA0RG_---1LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD1LB_1RE1RD_0RA0LG_---1RD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD---_0RE1LE_1LF1LE_1LG1RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD---_0LE1RE_1RF1RE_1RG1LF_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD---_1LF1LE_0RE1LD_1LG1RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD---_1RF1RE_0LE1RD_1RG1LF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RA_0LA1LE_0LC0RF_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LA_0RA1RE_0RC0LF_1RE0RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RE_1RC1LD_---1RA_0RE1LF_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LE_1LC1RD_---1LA_0LE1RF_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LB1RD_---1RE_1RA0RA_1LG1RG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0RB1LD_---1LE_1LA0LA_1RG1LG_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_13 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1LG_0RG1LE_---1LA_0LG0LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD1RG_0LG1RE_---1RA_0RG0RF_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RD_1RE1RB_1LE0LA_0RC0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LD_1LE1LB_1RE0RA_0LC0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RG_1RE0RA_1LF0LE_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LG_1LE0LA_1RF0RE_0RB0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_16 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RF1LD_1LE1LG_1LF0RB_1RA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_1LF1RD_1RE1RG_1RF0LB_1LA0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_17 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LF0RD_1RE1LE_0RC0LA_1LA1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1RF0LD_1LE1RE_0LC0RA_1RA1RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_18 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RC_0RE0RA_1RG1RF_0RB---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RD0LC_0LE0LA_1LG1LF_0LB---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_19 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LG1LD_0RB1LF_1RA1RG_---0RB_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RG1RD_0LB1RF_1LA1LG_---0LB_0LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_20 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0LD_1RE---_1LB0RA_1LG0LB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0RD_1LE---_1RB0LA_1RG0RB_1RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_21 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LE_0LD1RA_1LF1RB_1LA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1RE_0RD1LA_1RF1LB_1RA0LB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_22 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_0LF0LC_0RG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_0RF0RC_0LG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_23 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_1LF0LC_0RB---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_1RF0RC_0LB---_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5562_24 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_0LE0LC_0RF1LD_0RB1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_0RE0RC_0LF1RD_0LB1RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
