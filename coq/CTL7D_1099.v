(* CTL7D_1099.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1099) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_00 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD1LE_1LC0LC_1RA0LC_1RG0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1LD1RE_1RC0RC_1LA0RC_1LG0RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_01 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RA_0LD0LE_0RF0LB_1RA---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LA_0RD0RE_0LF0RB_1LA---_0RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_02 : ~halts (TM_from_str "1RB0RG_0LB0LC_1RD0RF_1LE1RA_1LF0LF_1RC0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB0RC_1LD0LF_1RE1LA_1RF0RF_1LC0RE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_03 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LD1LC_1LE0LB_0LF0LD_1LA---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1RD1RC_1RE0RB_0RF0RD_1RA---_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_04 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RE1LD_1LC0LA_---1RF_1LC1LA_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LE1RD_1RC0RA_---1LF_1RC1RA_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_05 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_0RF0LB_1LG1RF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_0LF0RB_1RG1LF_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_06 : ~halts (TM_from_str "1RB0RG_0LC1LG_1RE1RD_1LD0LB_1RF0RA_1RB---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RG_1LE1LD_1RD0RB_1LF0LA_1LB---_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_07 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RB1LD_1LE0LC_1RF0LD_1RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1LB1RD_1RE0RC_1LF0RD_1LA0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_08 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RE_1LE0LC_0LF1LD_0RG1RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LE_1RE0RC_0RF1RD_0LG1LC_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_09 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RF_1LE1RA_1LF0LB_0RD0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_0RD1LF_1RE1LA_1RF0RB_0LD0LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_10 : ~halts (TM_from_str "1RB0RG_0RC1LA_0LD---_1LE1RD_1RA0LF_1LD1LF_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_0RD---_1RE1LD_1LA0RF_1RD1RF_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_11 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LC0RD_1RA0LE_0LD1LF_1LG0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RC0LD_1LA0RE_0RD1RF_1RG0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_12 : ~halts (TM_from_str "1RB0RG_1LC---_0LA1LD_0LE0LD_1RE1LF_1LG1RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RA1RD_0RE0RD_1LE1RF_1RG1LA_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_13 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1RC_1RE0LD_1LF1RA_1LD1LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LD1LC_1LE0RD_1RF1LA_1RD1RF_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_14 : ~halts (TM_from_str "1RB0RG_1LC0LG_0LD0LC_0RE0LB_1RE0RF_1RA---_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_0RD0RC_0LE0RB_1LE0LF_1LA---_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1099_15 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RD0LC_1RE0LE_0RF1RB_0LB0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LD0RC_1LE0RE_0LF1LB_0RB0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1099_16 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1LE0LB_1RB1RF_0RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_1RE0RB_1LB1LF_0LA0LD_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1099_17 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0RD_1RC0LE_1LD0LE_1LE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0LD_1LC0RE_1RD0RE_1RE0LA_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_18 : ~halts (TM_from_str "1RB0RG_1LC0RF_---1LD_0LE0RE_1LA1LD_1RA1LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---1RD_0RE0LE_1RA1RD_1LA1RF_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_19 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LC_1RA0RC_0LC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_1RC0RC_1LA0LC_0RC0LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_20 : ~halts (TM_from_str "1RB0RG_1LC0RG_0LF0LD_0RE1LB_0LB---_1LA0LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_0RF0RD_0LE1RB_0RB---_1RA0RE_1LA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_21 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LD0LB_0LE0RA_0RE0LF_1LG---_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1RD0RB_0RE0LA_0LE0RF_1RG---_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_22 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RD0LB_0RE1RC_1LD1RA_0LA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0LD0RB_0LE1LC_1RD1LA_0RA0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_23 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RD0LB_0RE1RC_1RA1RA_0LA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0LD0RB_0LE1LC_1LA1LA_0RA0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1099_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1RD0RE_0RF1LG_1LA---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1LD0LE_0LF1RG_1RA---_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
