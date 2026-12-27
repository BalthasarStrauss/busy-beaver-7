(* CTL7D_4397.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4397) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_00 : ~halts (TM_from_str "1RB---_0LC1LD_1RF1LA_0LD1LE_1LB0LE_0RF0RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1LF1RA_0RD1RE_1RB0RE_0LF0LG_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_01 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RG_1LD0LE_1LF0LG_0LA1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD1LG_1RD0RE_1RF0RG_0RA1RE_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_02 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LC_1LE0LG_1LA1LC_0RF1RD_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RC_1RE0RG_1RA1RC_0LF1LD_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_03 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0LF_0LE0RE_0RA1LF_1LD0LG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0RD0RF_0RE0LE_0LA1RF_1RD0RG_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_04 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1RD_0RB0RD_1LE1LF_0LG0LD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1LD_0LB0LD_1RE1RF_0RG0RD_0LG0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_05 : ~halts (TM_from_str "1RB---_1LC1RE_0RE1RD_1LA0LD_1LF0RB_---0LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE1LD_1RA0RD_1RF0LB_---0RG_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LF1LD_0RE0LC_1LG0LF_1LA0RD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RF1RD_0LE0RC_1RG0RF_1RA0LD_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_07 : ~halts (TM_from_str "1RB---_1LC1RG_0RG1LD_1RD0LE_0LE1LF_1LA0LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LG1RD_1LD0RE_0RE1RF_1RA0RF_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_08 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0RB_1LE0LG_1LF0LE_0LG0LE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD0LB_1RE0RG_1RF0RE_0RG0RE_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_09 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1LE_1LE0RG_1LF0LE_0LG0LE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1RE_1RE0LG_1RF0RE_0RG0RE_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_1LF1LE_1RC1LC_0LG0RG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_1RF1RE_1LC1RC_0RG0LG_0LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LD1LF_0LE1LF_0RA0RE_1LG---_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1RD1RF_0RE1RF_0LA0LE_1RG---_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_12 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0RD_0RG1LE_0LF1LA_1RD---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0LD_0LG1RE_0RF1RA_1LD---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_13 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LF0LD_1RE0LG_0RE1RC_0RC1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RF0RD_1LE0RG_0LE1LC_0LC1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_14 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RE0LD_1RC---_0RE1RF_1LB0LC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LE0RD_1LC---_0LE1LF_1RB0RC_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_15 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_1RE0RF_0RF0RB_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_1LE0LF_0LF0LB_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_16 : ~halts (TM_from_str "1RB0LA_1LC1LA_1LG0LD_1RE---_0RE1RF_1LF0LC_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_1RG0RD_1LE---_0LE1LF_1RF0RC_0LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_17 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LG0LD_1RE---_0RE1RF_1LB0LC_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RG0RD_1LE---_0LE1LF_1RB0RC_0LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_18 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RG_1LF0LE_1LA0LD_0LA---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LG_1RF0RE_1RA0RD_0RA---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4397_19 : ~halts (TM_from_str "1RB0LA_1RC0RC_1RD0LD_1RE1LA_1LD0RF_0RF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_1LD0RD_1LE1RA_1RD0LF_0LF0LG_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4397_20 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA---_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA---_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_21 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LB0LD_1RD1RA_1LF1RG_1LB0RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RB0RD_1LD1LA_1RF1LG_1RB0LF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_22 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LD0RE_0LE1LD_0RF1LG_1RB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_0RD0LE_0RE1RD_0LF1RG_1LB---_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_23 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LE_0LD1LE_0LC1RG_1RC---_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RE_0RD1RE_0RC1LG_1LC---_0LG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4397_24 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_0RC1LB_0RG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_0LC1RB_0LG0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
