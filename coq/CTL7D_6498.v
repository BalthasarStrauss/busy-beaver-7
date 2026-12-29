(* CTL7D_6498.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6498) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_00 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RB1RD_0RG0LA_1LC0RF_1RC---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1LB1LD_0LG0RA_1RC0LF_1LC---_1RB0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_01 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1LE1LE_1LB1RB_0RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1RE1RE_1RB1LB_0LG1LE_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RA_0RF0RB_1RG0LF_---0LC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LA_0LF0LB_1LG0RF_---0RC_0LB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_03 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD0RD_1RE0LA_1LA0LF_0LG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1LD0LD_1LE0RA_1RA0RF_0RG1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6498_04 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RA_1LA0RC_0LF1RG_---0RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1LA_1RA0LC_0RF1LG_---0LB_1RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_05 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_0RG0LA_1LC0LB_0LA1RC_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LF1LD_0LG0RA_1RC0RB_0RA1LC_1RE0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_06 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1RE0LA_1LA0RE_0RD1LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD---_1LE0RA_1RA0LE_0LD1RG_0RE0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_07 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RD_1RE0LA_1RA0LA_0LA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0LD_1LE0RA_1LA0RA_0RA1RA_---0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_08 : ~halts (TM_from_str "1RB1LF_1LC0RF_---1LD_1RE1LC_0LF0RB_1RD0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_---1RD_1LE1RC_0RF0LB_1LD0RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_09 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_0RE1RE_1RA0LB_1LE1LA_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_0LE1LE_1LA0RB_1RE1RA_0RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_10 : ~halts (TM_from_str "1RB1LG_0LB1RC_0LD0LA_1LF0RE_1LC0RD_1RE0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0RD0RA_1RF0LE_1RC0LD_1LE0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_11 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD0RC_1RE1LA_1RC0LD_1RE---_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD0LC_1LE1RA_1LC0RD_1LE---_0RC0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_12 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LC_1LE0RB_1RA0LF_0RD1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LD0RC_1RE0LB_1LA0RF_0LD1RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6498_13 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD1RF_0LF1LE_1LF0LB_0LA1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD1LF_0RF1RE_1RF0RB_0RA1LB_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_14 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD0RA_1LE---_1LB0LE_0RA0LC_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD0LA_1RE---_1RB0RE_0LA0RC_1LG0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6498_15 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD---_1LE1LD_0RA0LD_1RG1RB_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD---_1RE1RD_0LA0RD_1LG1LB_0RD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_16 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0RE1RG_0LB1LF_0RA1LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0LE1LG_0RB1RF_0LA1RG_0RF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_17 : ~halts (TM_from_str "1RB1RB_1RC1RF_0RD1LG_1LE0LD_1LF0RA_0RG1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_0LD1RG_1RE0RD_1RF0LA_0LG1LD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_18 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RA1RD_1LC0RE_1LF0RD_0LF0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_0LA1LD_1RC0LE_1RF0LD_0RF0RD_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_19 : ~halts (TM_from_str "1RB1RC_1LA0LD_0RF1LD_---0RE_1RA0LF_1LG0RB_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_0LF1RD_---0LE_1LA0RF_1RG0LB_1RA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_20 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE0LD_0RB1LB_1RG0RF_1RA---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE0RD_0LB1RB_1LG0LF_1LA---_0RC1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_21 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG0LD_0RF1LB_0LD0RF_1RA---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LG0RD_0LF1RB_0RD0LF_1LA---_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_22 : ~halts (TM_from_str "1RB1RC_1LA0LG_0RG0LD_0RF1LE_0LD0LE_1RA---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RG_0LG0RD_0LF1RE_0RD0RE_1LA---_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_23 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RF0LD_0LE1LG_1RC1LE_0LB---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LF0RD_0RE1RG_1LC1RE_0RB---_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6498_24 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA1LE_1LC---_0LD0LB_0RF0RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_0RA1RE_1RC---_0RD0RB_0LF0LG_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
