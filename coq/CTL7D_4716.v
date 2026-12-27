(* CTL7D_4716.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4716) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_00 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC0LD_0RE0LG_1RE1RA_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC0RD_0LE0RG_1LE1LA_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_01 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC0LD_0RE1LG_1RB0RC_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC0RD_0LE1RG_1LB0LC_0RA1RF_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_02 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1LD_1RE1LG_0RB1LF_0RG1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC1RD_1LE1RG_0LB1RF_0LG1RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_03 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RB_1LD0LE_0RA0LG_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LB_1RD0RE_0LA0RG_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LC0LD_0RE0LG_1RB0LF_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RC0RD_0LE0RG_1LB0RF_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_05 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RG_1LE---_1LF0LC_1LA1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LG_1RE---_1RF0RC_1RA1RE_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1LB_1LF1RE_1RD0LB_1LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1RB_1RF1LE_1LD0RB_1RE1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4716_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LG1LD_1LE0RD_1LA0LB_1LA1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RG1RD_1RE0LD_1RA0RB_1RA1LD_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4716_08 : ~halts (TM_from_str "1RB0LF_1LC1LD_---1RD_1LA0RE_1RD1RG_1LA0LB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_---1LD_1RA0LE_1LD1LG_1RA0RB_1LE0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_09 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1LA_1LE0RF_0LF0LC_1LG0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1RA_1RE0LF_0RF0RC_1RG0LD_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0RG_0LE1LD_1RA0RF_0RA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0RD0LG_0RE1RD_1LA0LF_0LA1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_11 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0RA_0LE---_1RC1LF_1LB0LG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD0LA_0RE---_1LC1RF_1RB0RG_0LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_12 : ~halts (TM_from_str "1RB0LG_0LC---_1RG0RD_1LE0RC_1LF0LE_1LC1LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LG0LD_1RE0LC_1RF0RE_1RC1RA_1RE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_13 : ~halts (TM_from_str "1RB0LG_0LC0RD_---0LD_1RE1LA_0LF0RB_1LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---0RD_1LE1RA_0RF0LB_1RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0LC_1LE1LA_1RG0RF_1LC0RE_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0RC_1RE1RA_1LG0LF_1RC0LE_1RC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_15 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RE0LD_1RE---_0RE1RF_1LA0RE_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_1LE0RD_1LE---_0LE1LF_1RA0LE_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_16 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LC_1RE1LA_1RF1RD_1LD0RE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RC_1LE1RA_1LF1LD_1RD0LE_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_17 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_1LE1LD_1RF1RA_---0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LE_1RE1RD_1LF1LA_---0LG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RA_1LE1RF_1LC1LE_---0RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD1LA_1RE1LF_1RC1RE_---0LA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_19 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LG1LE_---0LF_0RD0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RG1RE_---0RF_0LD0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_20 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LG1LE_---0LF_1LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RG1RE_---0RF_1RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_21 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_0LE1LF_---0RB_0LA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RD1LC_0RE1RF_---0LB_0RA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_22 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0LF1LG_1RF0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0RF1RG_1LF0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4716_23 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_0RA0LF_0LG0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_0LA0RF_0RG0RA_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4716_24 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LA1LD_0RB1LE_1RA1LF_1LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_0RA1RD_0LB1RE_1LA1RF_1RG0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
