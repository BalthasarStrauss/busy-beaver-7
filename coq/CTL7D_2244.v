(* CTL7D_2244.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2244) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2244_00 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1LE_1RE1LD_1RB0LC_---1RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1RE_1LE1RD_1LB0RC_---1LG_0LE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_01 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LC_1LA0LE_0LE1LC_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RC_1RA0RE_0RE1RC_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_02 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LG_1LF1RE_1RF0RD_1LA0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RG_1RF1LE_1LF0LD_1RA0LC_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_03 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1RA_1LE0LD_1LB0RG_0RE1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1LA_1RE0RD_1RB0LG_0LE1RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_04 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1LB_1LA1LC_0RG1RA_1LF0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_0RD1RB_1RA1RC_0LG1LA_1RF0LD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_05 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RG1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LG1LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2244_06 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD---_1LE0LF_1LF0LB_1RA0LE_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD---_1RE0RF_1RF0RB_1LA0RE_1RD1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_07 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_0RF0LB_1RG1RF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_0LF0RB_1LG1LF_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_08 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1RE1LD_1LB0LF_0RC1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LA_1LE1RD_1RB0RF_0LC1RE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_09 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RB_1LB0RA_1LF0LA_1LC0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LB_1RB0LA_1RF0RA_1RC0RF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_10 : ~halts (TM_from_str "1RB0RG_0RC0LG_1RD---_1RE1LB_1LF0LA_1RD1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RG_1LD---_1LE1RB_1RF0RA_1LD1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2244_11 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RE_1LE1LC_1RF0LD_---1RA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD1LE_1RE1RC_1LF0RD_---1LA_1RG0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_12 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RD_1LE0LD_1LA0LC_1RB1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1LD_1RE0RD_1RA0RC_1LB1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_13 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LD_1LE0LC_0RF0LD_0RD1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0RD_1RE0RC_0LF0RD_0LD1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_14 : ~halts (TM_from_str "1RB0RG_0RC1RG_0LD0RF_0LE---_1LG1LF_1LC0LE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_0RD0LF_0RE---_1RG1RF_1RC0RE_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_15 : ~halts (TM_from_str "1RB0RG_1LC---_0LA1LD_0LE0LD_1RE1LF_1RA1RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RA1RD_0RE0RD_1LE1RF_1LA1LA_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_16 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RC_0LG0LE_0LF0LE_0LD1LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD1LC_0RG0RE_0RF0RE_0RD1RF_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_17 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_1RE0LC_1LD0RA_1LD1LF_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_1LE0RC_1RD0LA_1RD1RF_1RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_18 : ~halts (TM_from_str "1RB0RG_1LC---_1LG1LD_1LE1RE_0RF0LE_1LB1RA_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG1RD_1RE1LE_0LF0RE_1RB1LA_0LD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_19 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1LD_1LE1RA_0LF1LF_0RC0LE_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA1RD_1RE1LA_0RF1RF_0LC0RE_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_20 : ~halts (TM_from_str "1RB0RG_1LC---_1RF0LD_1RE0LC_1LD0RC_0RA0RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LF0RD_1LE0RC_1RD0LC_0LA0LG_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2244_21 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LD0RD_0RE1LB_0RB1RF_---1RA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1RD0LD_0LE1RB_0LB1LF_---1LA_1LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_22 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LD0LB_1RE0LC_0LF0RD_1RA0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1RD0RB_1LE0RC_0RF0LD_1LA0LF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2244_23 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE1LD_1RE1LB_---1LF_0LD1RA_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE1RD_1LE1RB_---1RF_0RD1LA_1RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2244_24 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RD1LB_---1RE_0RA1RF_1RA1LC_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_0LD1RB_---1LE_0LA1LF_1LA1RC_1LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
