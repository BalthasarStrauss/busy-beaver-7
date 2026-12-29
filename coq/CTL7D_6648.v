(* CTL7D_6648.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6648) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RA_1LE1RE_0LA0RF_0LC---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LA_1RE1LE_0RA0LF_0RC---_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_01 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0LA_0LE---_0RA1LF_1LC0RF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0RA_0RE---_0LA1RF_1RC0LF_1RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6648_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_0LE0RB_1RF1LA_1LG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_0RE0LB_1LF1RA_1RG0RB_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6648_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LG1LD_0RE1RA_1RA0RD_1LA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RG1RD_0LE1LA_1LA0LD_1RA0RC_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6648_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD---_0RE0RG_1LE0RF_1LA0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD---_0LE0LG_1RE0LF_1RA0RF_1LA0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0LE_0RF1LE_1LB0RA_1LC0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RB0RE_0LF1RE_1RB0LA_1RC0LG_1RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_06 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LE0RD_1LB0RF_1RD0LE_1LE0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RE0LD_1RB0LF_1LD0RE_1RE0LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6648_07 : ~halts (TM_from_str "1RB0LG_0LC0LD_0RF1LA_---1RE_1RC0LA_1RA0RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RD_0LF1RA_---1LE_1LC0RA_1LA0LA_1RB0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA1RE_0LC0RB_1LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA1LE_0RC0LB_1RG0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6648_09 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD1LG_0LE1LC_1LF1LD_1RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD1RG_0RE1RC_1RF1RD_1LA0RE_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_10 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RD1LD_0RE0LG_1LG0RF_1RA---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1LD1RD_0LE0RG_1RG0LF_1LA---_1RA1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6648_11 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD0LE_---1LC_1RA0LF_1LG0LC_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD0RE_---1RC_1LA0RF_1RG0RC_0LG1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_12 : ~halts (TM_from_str "1RB0RC_0RC1RB_1RD1RA_1RE0LG_1RF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1LD1LA_1LE0RG_1LF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_13 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RD0LD_1LC0LE_1LC0RF_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LD0RD_1RC0RE_1RC0LF_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_14 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE0LD_1LC1RG_0RF0LD_1RD1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE0RD_1RC1LG_0LF0RD_1LD1LE_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6648_15 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RD1RA_1LE0RG_1LF1LE_0RC0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LD1LA_1RE0LG_1RF1RE_0LC0RE_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6648_16 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LD0LD_1LE---_0RF1LG_0RA1RF_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1RD0RD_1RE---_0LF1RG_0LA1LF_0RE1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_17 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD0RG_1LA0LE_0LF---_0LB0LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD0LG_1RA0RE_0RF---_0RB0RD_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_18 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD1RF_0RG1RE_1LB0LB_1RG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD1LF_0LG1LE_1RB0RB_1LG0LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_19 : ~halts (TM_from_str "1RB0RE_0LC0LF_0RE0RD_1LC1RG_1RF0LF_1LE1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_0LE0LD_1RC1LG_1LF0RF_1RE1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_20 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RE1LD_0LB1RD_1RF1RE_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1LE1RD_0RB1LD_1LF1LE_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_21 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RA1LD_1RD0RF_1LG0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LA1RD_1LD0LF_1RG0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_22 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RF1LD_0RA---_0LG0LF_1LE1RD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1LF1RD_0LA---_0RG0RF_1RE1LD_0LC0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6648_23 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LD_1LE0RG_1LA0LC_1RD1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RD_1RE0LG_1RA0RC_1LD1LB_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6648_24 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LD0LB_1RD1RA_1LC0LF_1LG0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_0RD0RB_1LD1LA_1RC0RF_1RG0LD_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
