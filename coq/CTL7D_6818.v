(* CTL7D_6818.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6818) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_00 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LD1LB_1RA1RE_0LG0RF_0RA1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0RD1RB_1LA1LE_0RG0LF_0LA1LE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RA0RB_0RE0LB_1LF1RC_1LD0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LA0LB_0LE0RB_1RF1LC_1RD0RG_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_02 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0RF_0RA1RE_1LF0LA_1RG0LA_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0RD0LF_0LA1LE_1RF0RA_1LG0RA_0LD1LF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_03 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LE0LF_0RD0RA_1LG0LE_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LG_1RE0RF_0LD0LA_1RG0RE_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RG_0LA0LF_1LC0LE_1LD0RB_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD1LG_0RA0RF_1RC0RE_1RD0LB_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6818_05 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD---_0RE0LG_1RF1RB_0RG0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD---_0LE0RG_1LF1LB_0LG0RG_1RG0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6818_06 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1LE_1LB0RF_---0LF_1LG0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD1RE_1RB0LF_---0RF_1RG0LD_1LD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_07 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RF_1RE1LE_0LA0RB_1RA0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD1LF_1LE1RE_0RA0LB_1LA0LG_0RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6818_08 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RF_0LD1LA_0LA0LE_---0RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1LF_0RD1RA_0RA0RE_---0LG_1RG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6818_09 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RF_0LA0RB_---1LD_0RG1RA_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD1LF_0RA0LB_---1RD_0LG1LA_1RD1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RC_0LE0LG_1LF---_1LA0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD0LC_0RE0RG_1RF---_1RA0RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_11 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD1RG_1LE0LE_1LB0RF_0RC---_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD1LG_1RE0RE_1RB0LF_0LC---_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6818_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RF_1LA0LA_0RD0RF_0RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LF_1RA0RA_0LD0LF_0LD0RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_13 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD0RC_1LA0RF_0LF1RD_1LG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_0LD0LC_1RA0LF_0RF1LD_1RG1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6818_14 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD---_0RE1RD_0RF0RA_0RG0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1LD---_0LE1LD_0LF0LA_0LG0RG_1RG0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_15 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RG_1LE0LD_1RF0LC_---0RC_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LG_1RE0RD_1LF0RC_---0LC_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_16 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0LD_1LE1RB_0RG1RA_0LE0LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD0RD_1RE1LB_0LG1LA_0RE0RF_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_17 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD0RD_1LE0LF_1RA0RA_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_0RD0LD_1RE0RF_1LA0LA_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_18 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD0RD_1LE0LF_1RA1LC_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_0RD0LD_1RE0RF_1LA1RC_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_19 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RG_1RE1RA_1RF0RE_1LD0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD1LG_1LE1LA_1LF0LE_1RD0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6818_20 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0RG_1LE1RG_1LG0RA_0LE---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0LG_1RE1LG_1RG0LA_0RE---_1LC0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_21 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD0RD_1LE0LF_1RB0RA_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0RD0LD_1RE0RF_1LB0LA_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6818_22 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RE_0RE---_1RF0LB_0LG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LE_0LE---_1LF0RB_0RG1RB_0LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6818_23 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_1RE1RB_1RF1LE_0RB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_1LE1LB_1LF1RE_0LB0RG_---0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6818_24 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LE1RD_0LD0RE_1LA0LB_1LG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RE1LD_0RD0LE_1RA0RB_1RG0LE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
