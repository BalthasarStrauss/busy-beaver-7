(* CTL7D_3909.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3909) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RD_1LE1RA_0LA0LC_1RG1LF_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LD_1RE1LA_0RA0RC_1LG1RF_0LF0LE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3909_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RG_1LC1LE_0LA0RE_1LE1LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LG_1RC1RE_0RA0LE_1RE1RD_1RF1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_02 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_0RA1LF_1RC0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_0LA1RF_1LC0RA_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_03 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RE_1LB1RG_1LF1RC_1RG1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LE_1RB1LG_1RF1LC_1LG1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3909_04 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RG_1RA0LE_0LD1LD_---0RA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD1LG_1LA0RE_0RD1RD_---0LA_0LD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC0RD_1RE---_1LF0RF_1LA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC0LD_1LE---_1RF0LF_1RA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LE_1RF1LC_0LB0LG_1LA1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RE_1LF1RC_0RB0RG_1RA1LF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RE_1LE0LA_1RA0LA_0LG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LE_1RE0RA_1LA0RA_0RG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_08 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD1RA_0RD0LE_1RB1LE_0LG1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD1LA_0LD0RE_1LB1RE_0RG1RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_09 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0LE_1RE0RG_1LF0RA_1RE0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0RE_1LE0LG_1RF0LA_1LE0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_10 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RD_1LE1RF_1LA---_0LB1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RB1LD_1RE1LF_1RA---_0RB1LG_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_11 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD1RG_1RE0RA_1LF1RB_1LA1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD1LG_1LE0LA_1RF1LB_1RA1RC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_12 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD---_1LE0RA_0LA1RG_1LA1LF_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD---_1RE0LA_0RA1LG_1RA1RF_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_13 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD1RE_1LB1LE_0RB1RA_---0LC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD1LE_1RB1RE_0LB1LA_---0RC_0RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_14 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RE_1LE0RG_1RA0LF_1LB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1LD1LE_1RE0LG_1LA0RF_1RB1RA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_15 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_0LG0RE_1LF0LG_1LA0LA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_0RG0LE_1RF0RG_1RA0RA_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_16 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD---_1LE0RF_0LE1LA_1RG1LF_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD---_1RE0LF_0RE1RA_1LG1RF_0LB0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1LE_1LA1LE_1RE0RB_1LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1RE_1RA1RE_1LE0LB_1RG0RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RA_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LA_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_19 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD---_0RE1RA_1LF1RD_1LG1LA_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD---_0LE1LA_1RF1LD_1RG1RA_0LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_20 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0LD_0LC0RE_1RF1LE_1RC1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0RD_0RC0LE_1LF1RE_1LC1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_21 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0LD_0RC0RG_1RF1LE_1RC1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0RD_0LC0LG_1LF1RE_1LC1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_22 : ~halts (TM_from_str "1RB0LG_0LC---_1LF1RD_1RE1RC_1RC0RG_0LG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RF1LD_1LE1LC_1LC0LG_0RG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3909_23 : ~halts (TM_from_str "1RB0LG_0LC0LE_0LA1RD_0RE---_1RF0LA_1LA0RC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_0RA1LD_0LE---_1LF0RA_1RA0LC_1RB0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3909_24 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RF1LD_0LE1LF_1LA1LC_---1LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LF1RD_0RE1RF_1RA1RC_---1RE_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
