(* CTL7D_114.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 114) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_00 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD0LE_1RC0LF_---1LF_1RA1LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD0RE_1LC0RF_---1RF_1LA1RD_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_01 : ~halts (TM_from_str "1RB0RG_0RC1LG_1RD0LE_1RE0LF_1LC1LB_---1RA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RG_1LD0RE_1LE0RF_1RC1RB_---1LA_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_02 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_0LE---_0RA0LF_1LE0LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RE_0RE---_0LA0RF_1RE0RG_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_114_03 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD0LD_1LC0LE_0LG0RF_1RA---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD0RD_1RC0RE_0RG0LF_1LA---_1RC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_04 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD1LA_0RE1RB_1LF0RA_0LC0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD1RA_0LE1LB_1RF0LA_0RC0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_05 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD1LA_0RE1RB_1LF0RA_0LC1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD1RA_0LE1LB_1RF0LA_0RC1LC_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_114_06 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RA_1LE0LE_1LF1RE_1RC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LA_1RE0RE_1RF1LE_1LC0RD_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_114_07 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LC0LE_1LB1RF_0LA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RD_1RC0RE_1RB1LF_0RA0RB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_114_08 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LC0LE_1LB1RF_1LB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RD_1RC0RE_1RB1LF_1RB0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_114_09 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_1LC0LB_1LC0LF_1LB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RE_1RC0RB_1RC0RF_1RB0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_114_10 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_1LD1LB_1LC0LF_1LB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RE_1RD1RB_1RC0RF_1RB0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_114_11 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD---_1RE1LF_0RG0LD_1LE0LD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD---_1LE1RF_0LG0RD_1RE0RD_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_12 : ~halts (TM_from_str "1RB0RG_1LB0LC_0RD1LF_1RE0RF_1RD1RA_0LA1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_0LD1RF_1LE0LF_1LD1LA_0RA1LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_114_13 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RA0LD_1LF1LE_1LA0LD_0LC0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LA0RD_1RF1RE_1RA0RD_0RC0LC_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_114_14 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RE1LD_0LC1LC_0RA1RF_---1RA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LE1RD_0RC1RC_0LA1LF_---1LA_1RC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_15 : ~halts (TM_from_str "1RB0RG_1LC---_0LF0LD_1LE1LD_1RE0RC_1RF1RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RF0RD_1RE1RD_1LE0LC_1LF1LA_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_16 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0LD_1RE0LC_0RF1LA_0RA1RC_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD0RD_1LE0RC_0LF1RA_0LA1LC_1RG1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_17 : ~halts (TM_from_str "1RB0RG_1LC---_1LE0LD_0RC0LC_1LF0LG_1RA1RC_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RE0RD_0LC0RC_1RF0RG_1LA1LC_1LF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_18 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_1LE1LD_1RF0LG_0RC1RF_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA0RD_1RE1RD_1LF0RG_0LC1LF_1LE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_19 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LD1LB_1RE1LE_1RF0RC_0RA0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0RD1RB_1LE1RE_1LF0LC_0LA0LE_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_20 : ~halts (TM_from_str "1RB0RG_1LC0LC_0LE0RD_1RE1LB_1RF0LD_0RA0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_0RE0LD_1LE1RB_1LF0RD_0LA0LC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_21 : ~halts (TM_from_str "1RB0RG_1LC0LC_1LD0LC_0LE1RC_0RF0LB_1RA---_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1RD0RC_0RE1LC_0LF0RB_1LA---_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_22 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LB_1RE0RA_0RD0LC_0LD1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RB_1LE0LA_0LD0RC_0RD1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_23 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LB_1RE0RA_0RD1RC_0LD1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RB_1LE0LA_0LD1LC_0RD1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_114_24 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LB_1RE0RA_0RD1RF_0LD1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RB_1LE0LA_0LD1LF_0RD1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
