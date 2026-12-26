(* CTL7D_1780.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1780) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_00 : ~halts (TM_from_str "1RB1RF_0LC---_1RG0LD_1LE0RG_1RA1LC_0RG0LE_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LG0RD_1RE0LG_1LA1RC_0LG0RE_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_01 : ~halts (TM_from_str "1RB1RF_0LC---_1RG0RD_1LE0LG_1RA1LD_0RC1RA_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LG0LD_1RE0RG_1LA1RD_0LC1LA_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_02 : ~halts (TM_from_str "1RB1RF_0LC0LB_0LD1LC_0RE0LC_0RA1RE_1RG0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_0RD1RC_0LE0RC_0LA1LE_1LG0RF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_03 : ~halts (TM_from_str "1RB1RF_0LC0LB_0LD1LC_0RE0LC_0RA1RE_1RG0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_0RD1RC_0LE0RC_0LA1LE_1LG0RF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_04 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LD0RD_1RE0LD_1LB0RA_0RG1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1RD0LD_1LE0RD_1RB0LA_0LG1RB_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_05 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LD1LD_1LE0LB_1RF0LB_1RG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1RD1RD_1RE0RB_1LF0RB_1LG0LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_06 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LD1RC_1RA0LE_0LD1LE_0RC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1RD1LC_1LA0RE_0RD1RE_0LC0LG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_07 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RC0RD_1RE1RA_1LB---_1RD0LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1LC0LD_1LE1LA_1RB---_1LD0RG_1RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_08 : ~halts (TM_from_str "1RB1RF_0LC0LD_---1LD_1RE1LE_0RA0LB_1RG1RF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_---1RD_1LE1RE_0LA0RB_1LG1LF_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_09 : ~halts (TM_from_str "1RB1RF_0LC0LD_0LA0RD_1RE---_0RF0RE_1LB0LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_0RA0LD_1LE---_0LF0LE_1RB0RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_10 : ~halts (TM_from_str "1RB1RF_0LC0LD_0RA1LA_0LE1LD_0LF0LF_1RG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_0LA1RA_0RE1RD_0RF0RF_1LG0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1780_11 : ~halts (TM_from_str "1RB1RF_0LC0LD_1LD1LC_0RE1LB_0RA1RE_0RG1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1RD1RC_0LE1RB_0LA1LE_0LG1LD_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_12 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RA1LD_1RE1LC_0RG0RC_0RB0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LA1RD_1LE1RC_0LG0LC_0LB0RB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1780_13 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RE1LD_1LA1LB_0RA0RE_1RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LE1RD_1RA1RB_0LA0LE_1LA0LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1780_14 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RE1LD_1LB1LC_0RA1LB_1RG0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LE1RD_1RB1RC_0LA1RB_1LG0RG_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_15 : ~halts (TM_from_str "1RB1RF_0LC0LE_0LF1LD_1LA1LE_1RA1LB_1RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RE_0RF1RD_1RA1RE_1LA1RB_1LA1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_16 : ~halts (TM_from_str "1RB1RF_0LC0LE_1LF0RD_1LE0RF_1LB1LD_1RG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RE_1RF0LD_1RE0LF_1RB1RD_1LG0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_17 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LD1LC_0RE0LC_0RA1RE_1RG0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0RD1RC_0LE0RC_0LA1LE_1LG0RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_18 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_0LE0LE_0RF0LG_1LB1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_0RE0RE_0LF0RG_1RB1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_19 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_0LE0RC_0RF0LA_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_0RE0LC_0LF0RA_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_20 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_0LE0RC_0RF0LG_1LB1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_0RE0LC_0LF0RG_1RB1LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_21 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_1RC0LE_0RF0LA_1LB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_1LC0RE_0LF0RA_1RB0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_22 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_1RC0LE_0RF0LA_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_1LC0RE_0LF0RA_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_23 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_1RC0LE_0RF0LG_1LB1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_1LC0RE_0LF0RG_1RB1LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1780_24 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_1RC0LE_0RF0LG_1LB1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_1LC0RE_0LF0RG_1RB1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
