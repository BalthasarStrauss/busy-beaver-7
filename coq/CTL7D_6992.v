(* CTL7D_6992.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6992) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RE_1RE1LF_0LA0RF_0LG0RG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LE_1LE1RF_0RA0LF_0RG0LG_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_01 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RA_0RE0LE_1LF0LF_0LG0LC_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LA_0LE0RE_1RF0RF_0RG0RC_1LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_02 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RA_0RE0LG_0LC0RF_1RC1RD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LA_0LE0RG_0RC0LF_1LC1LD_1RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_03 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0LG_1LE1RF_0RF0LE_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0RG_1RE1LF_0LF0RE_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6992_04 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1LC0LD_1RB0RF_0LG0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LE0RD_1RC0RD_1LB0LF_0RG0LG_0LE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_05 : ~halts (TM_from_str "1RB---_1LC1RD_0RE1LA_1LD0RB_1RF1LF_0LG0LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LE1RA_1RD0LB_1LF1RF_0RG0RF_1LB0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LB_1RA0LB_1RB1LF_0LD0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RB_1LA0RB_1LB1RF_0RD0LG_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6992_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1LE0LD_1LA0LG_1LF0RB_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1RE0RD_1RA0RG_1RF0LB_1LC1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_08 : ~halts (TM_from_str "1RB---_1RC0LC_1LB0LD_1LC0RE_1RD0RF_1RG0RF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RB0RD_1RC0LE_1LD0LF_1LG0LF_1LA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1LE0LE_0LF1RB_1RG1LD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_1RE0RE_0RF1LB_1LG1RD_1LF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_10 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LA0RF_1LF0LF_0LG0RE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0LC_1RA0LF_1RF0RF_0RG0LE_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_11 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LF_0RD0RB_1LC1RD_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RF_0LD0LB_1RC1LD_0RF1RG_1RA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6992_12 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LE0LC_1RF1LA_0RG0LB_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RE0RC_1LF1RA_0LG0RB_0LF1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_13 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LG0LD_1RE---_1RF0RE_0LE0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RG0RD_1LE---_1LF0LE_0RE0LB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_14 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LE0LD_1RE---_1RF1LA_0LG0RB_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RE0RD_1LE---_1LF1RA_0RG0LB_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6992_15 : ~halts (TM_from_str "1RB0LA_1LC1LE_---0LD_0LE1LA_1RF1RC_0RF1RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_---0RD_0RE1RA_1LF1LC_0LF1LG_1RD0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_16 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE1LD_0LE0LF_1RA0RC_0LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE1RD_0RE0RF_1LA0LC_0RA0RG_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_17 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RB0LD_1LE1RC_1LC0LE_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0LB0RD_1RE1LC_1RC0RE_0LA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_18 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RB0LD_1LE1RG_1LC0LE_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0LB0RD_1RE1LG_1RC0RE_0LA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_19 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD1LC_1RE1LA_1LA0RF_1RG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD1RC_1LE1RA_1RA0LF_1LG1RA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_20 : ~halts (TM_from_str "1RB0LC_1LB1RC_0RD1LA_1LE1RF_1LC1RE_1RD1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_0LD1RA_1RE1LF_1RC1LE_1LD1LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_21 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0LG_1LE0LD_0RF0LD_0RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0RG_1RE0RD_0LF0RD_0LG1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6992_22 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_1LG0LE_1LC---_0RA0RC_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LB_1RG0RE_1RC---_0LA0LC_0RC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6992_23 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LF1RD_0RE1RG_1RC0LF_1LA1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_0RF1LD_0LE1LG_1LC0RF_1RA1RC_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6992_24 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_1LB1RD_1LF0RF_0LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0LF_0RB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
