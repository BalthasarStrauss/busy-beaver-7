(* CTL7D_3873.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3873) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LF1LD_1LE---_1LB0LG_1RG0LE_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RF1RD_1RE---_1RB0RG_1LG0RE_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA1LD_0LE1LG_0LB1LD_0RA1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA1RD_0RE1RG_0RB1RD_0LA1LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LC_1RE0LG_0LF1RB_1LD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RC_1LE0RG_0RF1LB_1RD1RF_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_03 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RG0LD_0RE1LD_1LF0LA_1RA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LG0RD_0LE1RD_1RF0RA_1LA0RF_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1RC_1LE1LD_1RA0LC_1RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1LC_1RE1RD_1LA0RC_1LG1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3873_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_0RB1LC_1RA0LC_0RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RE0RD_0LB1RC_1LA0RC_0LD1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RE0LD_1LA0LA_1RB1RC_0LG1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LE0RD_1RA0RA_1LB1LC_0RG1RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RG0RD_0RA0LE_1LF---_0LB1LC_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LG0LD_0LA0RE_1RF---_0RB1RC_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3873_09 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RA1RB_0LB1LE_1LD---_1RA1RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LA1LB_0RB1RE_1RD---_1LA1LG_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_10 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA1RD_0RG1LE_---0LF_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RA1LD_0LG1RE_---0RF_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_11 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RE1LD_1RE0LC_1RA0LF_0LA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0LE1RD_1LE0RC_1LA0RF_0RA1LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_12 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LA1RD_0RB1LE_---0LF_1RG0LD_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RA1LD_0LB1RE_---0RF_1LG0RD_0LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_0RG0LB_1RB1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_0LG0RB_1LB1LD_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3873_14 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_0RE0RG_0RF0LA_1RA1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA0RC_0LE0LG_0LF0RA_1LA1RD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_15 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1RC_0RA0LE_1LF0LB_---1RD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1LC_0LA0RE_1RF0RB_---1LD_0LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_16 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1RE1RG_1LB0LB_1RA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1LE1LG_1RB0RB_1LA0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3873_17 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RG_1RE1RB_1LF1LB_0RF1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD0LG_1LE1LB_1RF1RB_0LF1RA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_18 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RB_0RE1RG_1LE0LB_1LB0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD0LB_0LE1LG_1RE0RB_1RB0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_19 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0LE_1LE1RD_0RA1LC_---1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0RE_1RE1LD_0LA1RC_---1LG_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_20 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LB1RE_---1LC_1RA1LE_1LG1RF_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RB1LE_---1RC_1LA1RE_1RG1LF_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_21 : ~halts (TM_from_str "1RB0RF_1RC0RE_0RD---_1LE1LG_1RA0RG_0LG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0LD---_1RE1RG_1LA0LG_0RG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_22 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0RG_1RF0LE_1RG0LD_0RG---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0LG_1LF0RE_1LG0RD_0LG---_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_23 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD1RG_1LC1RE_1RF0LB_1LB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD1LG_1RC1LE_1LF0RB_1RB1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3873_24 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RA_1LE0LD_1LB1RF_1RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD1LA_1RE0RD_1RB1LF_1LG1RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
