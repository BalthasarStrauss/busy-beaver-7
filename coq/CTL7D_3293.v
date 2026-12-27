(* CTL7D_3293.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3293) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_00 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LF_1LA0LE_1LA1LD_1RB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RF_1RA0RE_1RA1RD_1LB0LG_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_01 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1LA_1LE1LD_1RF0LE_1RA1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1RA_1RE1RD_1LF0RE_1LA1RC_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_02 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1LB_1RE1LE_0RA1LF_0LE0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1RB_1LE1RE_0LA1RF_0RE0RD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_03 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1LF_0LE1RE_1RA1LC_1RG1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1RF_0RE1LE_1LA1RC_1LG1RD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3293_04 : ~halts (TM_from_str "1RB0LA_1RC1LB_1RD1RC_0RE1RF_0LF0RB_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_1LD1LC_0LE1LF_0RF0LB_1RA1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_05 : ~halts (TM_from_str "1RB0LA_1RC1LG_0RD1RG_1RE0LF_0LF1RA_---0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_0LD1LG_1LE0RF_0RF1LA_---0RG_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3293_06 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RD_1RF1LE_1RC0LA_0RC1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LD_1LF1RE_1LC0RA_0LC1LA_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_07 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RA_1LE0LD_0LF0LE_1RF0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LA_1RE0RD_0RF0RE_1LF0LC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_08 : ~halts (TM_from_str "1RB0LB_0LC0RA_1LD1LC_0RE1LB_1LF1RF_0LB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LA_1RD1RC_0LE1RB_1RF1LF_0RB0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_09 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1LB_1LE---_1RB1LG_0RG1LE_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1RB_1RE---_1LB1RG_0LG1RE_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_10 : ~halts (TM_from_str "1RB0LB_0LC0RG_---0LD_1LE0LG_0LF1LE_0RA0LD_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_---0RD_1RE0RG_0RF1RE_0LA0RD_1LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_11 : ~halts (TM_from_str "1RB0LB_0LC1LA_0RD0LB_1RE0LD_1RF---_1RG1RC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_0LD0RB_1LE0RD_1LF---_1LG1LC_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_12 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RE1LD_0LC0LA_0RF0RG_1LG0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_1LE1RD_0RC0RA_0LF0LG_1RG0LC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_13 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LD1LB_1RE0RG_0RA0RA_1LA1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1RD1RB_1LE0LG_0LA0LA_1RA1RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_14 : ~halts (TM_from_str "1RB0LB_0LC1RD_1RE1LA_1LC0RF_0RA---_0RG0LD_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LD_1LE1RA_1RC0LF_0LA---_0LG0RD_1LC0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_15 : ~halts (TM_from_str "1RB0LB_0RC0LB_0RD1RF_0LE1RA_1LF1LD_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RB_0LD1LF_0RE1LA_1RF1RD_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_16 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RB_1LE0LA_0LF0LF_1RC1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1LB_1RE0RA_0RF0RF_1LC1RC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_17 : ~halts (TM_from_str "1RB0LB_0RC0RE_1RD---_0LB0RB_1LF1RE_1LG1LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1LD---_0RB0LB_1RF1LE_1RG1RA_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_18 : ~halts (TM_from_str "1RB0LB_0RC0RF_1RD1RA_1LE0LD_1LB1LC_1RC1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1LD1LA_1RE0RD_1RB1RC_1LC1LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3293_19 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0RD_1LE---_1LA0LF_0LB0RB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0LD_1RE---_1RA0RF_0RB0LB_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_20 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0LF_1RE0LA_1LB0RD_1LG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0RF_1LE0RA_1RB0LD_1RG0LD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_21 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RE_1LE---_0LA0LF_0RG1LF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LE_1RE---_0RA0RF_0LG1RF_1RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_22 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE0RA_0LF1LF_0LA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE0LA_0RF1RF_0RA0LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_23 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0LC_0RE---_1LF1RE_1LG0LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0RC_0LE---_1RF1LE_1RG0RA_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3293_24 : ~halts (TM_from_str "1RB0LB_0RC1RD_0LD1LC_1LE0RE_0RG0LF_1RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_0RD1RC_1RE0LE_0LG0RF_1LA1RF_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
