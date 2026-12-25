(* CTL7D_377.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 377) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_1LE0RF_1RB1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_1RE0LF_1LB1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_01 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_1RE0LA_1RB0LC_0RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LD_1LE0RA_1LB0RC_0LA0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_02 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_1RE0LA_1RB0LC_0RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LD_1LE0RA_1LB0RC_0LA0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_03 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0RF_1LE1LG_0LA0LC_0RC0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0LF_1RE1RG_0RA0RC_0LC0RA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_04 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RA_0LE0RD_1LA0RC_0RC0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LA_0RE0LD_1RA0LC_0LC0LG_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_05 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0RF_1LE1LE_0LA0LE_1LA---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0LF_1RE1RE_0RA0RE_1RA---_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_06 : ~halts (TM_from_str "1RB0LD_1LB0RC_1LD1RC_1LG1LE_1LF1LA_1LA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_1RD1LC_1RG1RE_1RF1RA_1RA0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_07 : ~halts (TM_from_str "1RB0LD_1LB1LC_0RA0LE_1LA0LA_0LF1RC_1RF0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_0LA0RE_1RA0RA_0RF1LC_1LF0LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_08 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0RA_0RE0LG_1RF1LF_1LG1RC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RE0LA_0LE0RG_1LF1RF_1RG1LC_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_09 : ~halts (TM_from_str "1RB0LD_1LC0LD_0RD1RC_1LE1RF_1LB0LE_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RD_0LD1LC_1RE1LF_1RB0RE_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_10 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LG0LD_1RE0LE_0RB1LA_0RD---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1RG0RD_1LE0RE_0LB1RA_0LD---_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_11 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RE0LD_1RC1LF_1RF1RB_0LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LE0RD_1LC1RF_1LF1LB_0RG0RA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_12 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LE1LD_1RB0LG_0LF---_0RF1RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0RE1RD_1LB0RG_0RF---_0LF1LD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_377_13 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1LA_1RE0LC_1RF0RD_0RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1RD1RA_1LE0RC_1LF0LD_0LA1LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_14 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RF0RD_0LG1LE_0LC0LA_0LF1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1LF0LD_0RG1RE_0RC0RA_0RF1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_15 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RA_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1LA_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_16 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RF0LD_1LA0LE_1RC1LD_0RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1LF0RD_1RA0RE_1LC1RD_0LA1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA0LE_1RB1LF_1RB0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA0RE_1LB1RF_1LB0RG_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_18 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_1LE0LC_1LA0LE_1RB0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_1RE0RC_1RA0RE_1LB0LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_19 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA0RD_1LA0LE_1LB0RG_0RE1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA0LD_1RA0RE_1RB0LG_0LE1RC_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_377_20 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA1LD_0LE0RE_1LF1RB_0LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA1RD_0RE0LE_1RF1LB_0RC0RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_21 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1RC_0RE1LA_1LB0LA_1RG1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD1LC_0LE1RA_1RB0RA_1LG1LC_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_22 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LF0LD_1LE0LG_1LC1LE_1LA---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RF0RD_1RE0RG_1RC1RE_1RA---_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_377_23 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1RA_0RF1LE_1RF0LA_0LB0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1LA_0LF1RE_1LF0RA_0RB0LC_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_377_24 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1RD_1LB1LA_---1RF_0RD0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE1LD_1RB1RA_---1LF_0LD0LG_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
