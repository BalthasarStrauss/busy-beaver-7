(* CTL7D_3657.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3657) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3657_00 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD1LD_1RD1LE_1RF0LF_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LD1RD_1LD1RE_1LF0RF_1LA1RG_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LA1LA_0RB1LA_1LF0LD_1LG1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RA1RA_0LB1RA_1RF0RD_1RG1RF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1LE1RD_1RB0LF_0RB0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1RE1LD_1LB0RF_0LB0RG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_---0RD_1LE1RD_1LG1LF_1RD1LA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_---0LD_1RE1LD_1RG1RF_1LD1RA_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3657_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_---1LD_1LE0LE_1LA1LG_0LG0RD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_---1RD_1RE0RE_1RA1RG_0RG0LD_0LA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG1LD_1LE0RD_1LA0LB_1RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG1RD_1RE0LD_1RA0RB_1LG1LD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3657_06 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA0RD_0LF1RC_0LF1LG_1RA1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA0LD_0RF1LC_0RF1RG_1LA1RC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_07 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RB1LA_0RB1RA_1RF1LE_---1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LB1RA_0LB1LA_1LF1RE_---1RG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_08 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LE1RD_0RB1LB_1LF0RC_0LA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RE1LD_0LB1RB_1RF0LC_0RA1RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_0LE1LD_1RC1LE_0RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_0RE1RD_1LC1RE_0LG1LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_11 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LE_1RE0RG_1LF1RG_1LC0LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RE_1LE0LG_1RF1LG_1RC0RF_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_12 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RA_1LE1LC_1RF0LD_0RD0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LA_1RE1RC_1LF0RD_0LD0LG_1LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_13 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RE_1LB0LG_1LA0RB_---1LD_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD0LE_1RB0RG_1RA0LB_---1RD_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_14 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RF_0LE0LA_1RA0LA_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LF_0RE0RA_1LA0RA_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_15 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0LD_1LE1RB_0LF1LG_1LA0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0RD_1RE1LB_0RF1RG_1RA0LD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LE0LD_1LA1LB_1RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RE0RD_1RA1RB_1LA1LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RG_0RF1LE_1LD1LA_---1LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LG_0LF1RE_1RD1RA_---1RB_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3657_18 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RA_0RF1LE_1LC1LF_0LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LA_0LF1RE_1RC1RF_0RG0RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_19 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RF_1RA1LE_0LD0LE_1RC0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LF_1LA1RE_0RD0RE_1LC0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_20 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LE_1LE0LC_1RF0RG_---1RA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1RE_1RE0RC_1LF0LG_---1LA_0LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_21 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RE1LA_1RA0LA_1RG0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0LE1RA_1LA0RA_1LG0RG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_22 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LA_1LB1LD_0LF0RD_0RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1RA_1RB1RD_0RF0LD_0LG0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3657_23 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RE_1LA0LF_1RG0LD_1LA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LE_1RA0RF_1LG0RD_1RA1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3657_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0LF_---1LA_1LA1LC_1LE0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1RD0RF_---1RA_1RA1RC_1RE0LG_1LF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
