(* CTL7D_6596.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6596) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LG_1LG0RA_0RB0RD_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RG_1RG0LA_0LB0LD_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_01 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1RG_0RF0LD_1LD0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC1LG_0LF0RD_1RD0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RD_0RG0LF_1LE0LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LD_0LG0RF_1RE0RB_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RF_0RG0LF_1LE0LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LF_0LG0RF_1RE0RB_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_04 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LD_0RF0LD_1LG1RA_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RD_0LF0RD_1RG1LA_0RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_1LE0LD_0RF0LD_1LC1RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RG_1RE0RD_0LF0RD_1RC1LA_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_06 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_1LE1LF_0RF0LC_1LC0RA_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RG_1RE1RF_0LF0RC_1RC0LA_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6596_07 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LA_0RE0LE_1RF1RA_1LG0LC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RA_0LE0RE_1LF1LA_1RG0RC_0RB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_08 : ~halts (TM_from_str "1RB---_1LC0LF_1LF0RD_0LB0LE_1LD1LA_0RG1RF_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RF0LD_0RB0RE_1RD1RA_0LG1LF_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6596_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_1LE0LB_1RB0RD_0RG0RA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_1RE0RB_1LB0LD_0LG0LA_1LD0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6596_10 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0LE_1LD1LB_0LF0RA_1LG1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD0RE_1RD1RB_0RF0LA_1RG1LF_0RA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LG_1RE0LE_1LD0LF_1RC0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RG_1LE0RE_1RD0RF_1LC0LG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0RC1LC_0LE0RA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0LC1RC_0RE0LA_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_1RB1LC_1LB0RE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_1LB1RC_1RB0LE_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_---1LE_1LB0LE_1LE0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_---1RE_1RB0RE_1RE0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_15 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LF_0LD1LE_1LB0LE_1LC0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0RF_0RD1RE_1RB0RE_1RC0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_16 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RA_1LE1LF_1RG0LF_0RB0LD_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD1LA_1RE1RF_1LG0RF_0LB0RD_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_17 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RE0LD_1LC0LB_0RA0RF_1RG---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0LE0RD_1RC0RB_0LA0LF_1LG---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6596_18 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD0RF_1LF0LE_0LC1LC_1LG1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD0LF_1RF0RE_0RC1RC_1RG1LB_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_19 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD1RA_0LE0RE_0RG0LB_1LA---_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD1LA_0RE0LE_0LG0RB_1RA---_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6596_20 : ~halts (TM_from_str "1RB0LB_0LC---_0RA1RD_1RE0LE_0LF0RG_0RA1LF_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_0LA1LD_1LE0RE_0RF0LG_0LA1RF_1LC1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6596_21 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RD1LC_0LE0LD_0RF1RA_1RA---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LD1RC_0RE0RD_0LF1LA_1LA---_1LE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_22 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RF1RD_0LE---_1LA1LE_0RA0RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_1LF1LD_0RE---_1RA1RE_0LA0LG_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_23 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RG_1LB1LF_0LA0LA_0LF1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1LD0LG_1RB1RF_0RA0RA_0RF1LC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6596_24 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD0RF_1LB0LE_0RB0LD_1RG0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_1RD0LF_1RB0RE_0LB0RD_1LG0LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
