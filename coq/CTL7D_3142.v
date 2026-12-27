(* CTL7D_3142.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3142) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_00 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1LD_1LE0RF_1RB0LF_0RG0LE_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1RD_1RE0LF_1LB0RF_0LG0RE_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_01 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1RC_1RE1RA_1LF1LF_0LG0LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD1LC_1LE1LA_1RF1RF_0RG0RE_0LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_02 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1LE_0RE1LC_1RF0RG_0RA0LD_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1RE_0LE1RC_1LF0LG_0LA0RD_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_03 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RF_1LE0LG_1LC1LE_1RD0LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LF_1RE0RG_1RC1RE_1LD0RF_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LE0LD_1LF0LC_1LA0LG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1RE0RD_1RF0RC_1RA0RG_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3142_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RE0LD_0RF0LG_0LC1RD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1LE0RD_0LF0RG_0RC1LD_1LB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_06 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0LD0LB_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0RD0RB_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_07 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0LE_1LC1RA_1RF0LC_0RG1LB_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0RE_1RC1LA_1LF0RC_0LG1RB_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3142_08 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_1LE0LD_0LF0RC_1RG1LD_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_1RE0RD_0RF0LC_1LG1RD_1LE1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_09 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RA1LD_0LC1LA_0RF1RC_0RC0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1LA1RD_0RC1RA_0LF1LC_0LC0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_10 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LA0LG_1RE1LA_0RF0RB_1LG---_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RA0RG_1LE1RA_0LF0LB_1RG---_1RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_11 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_12 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LD1RG_1LE---_1RB0LF_1LE0LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RD1LG_1RE---_1LB0RF_1RE0RE_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_13 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_14 : ~halts (TM_from_str "1RB0LA_0RC1RC_1RD0LA_1LE0RG_0LF0LD_1RB---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1LD0RA_1RE0LG_0RF0RD_1LB---_1RD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_15 : ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_1RG1LE_0RF0LB_1RG1RE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_---1RA_1LG1RE_0LF0RB_1LG1LE_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_16 : ~halts (TM_from_str "1RB0LA_1LC0RA_0LD1RD_1RE1RE_1LF0RB_0LG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_0RD1LD_1LE1LE_1RF0LB_0RG0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3142_17 : ~halts (TM_from_str "1RB0LA_1LC0RA_0LF1LD_0RE0RG_---0LB_1RA1LC_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_0RF1RD_0LE0LG_---0RB_1LA1RC_1RC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LD1LB_0RE0LC_1LA1RF_1RG1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RD1RB_0LE0RC_1RA1LF_1LG1RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_19 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD0LB_1LA0RF_0LD0RD_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD0RB_1RA0LF_0RD0LD_1LG1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_20 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RD0LD_1RE1RG_0RF---_1LF1RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_1LD0RD_1LE1LG_0LF---_1RF1LA_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_21 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_0LF1LE_0RC1LC_1RE0LE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_0RF1RE_0LC1RC_1LE0RE_1RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_22 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1RF0LE_1LA0RC_1RE0RD_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1LF0RE_1RA0LC_1LE0LD_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3142_23 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RG_1LE0RF_1LF1LE_1RG1RC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LG_1RE0LF_1RF1RE_1LG1LC_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3142_24 : ~halts (TM_from_str "1RB0LA_1RC0LC_0RD1RE_0LE0RF_1LA0RA_1LG0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_0LD1LE_0RE0LF_1RA0LA_1RG0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
