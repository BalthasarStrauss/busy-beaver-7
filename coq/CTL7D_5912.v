(* CTL7D_5912.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5912) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5912_00 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LE1LA_0RF1LE_1RF0LB_1LG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1RE1RA_0LF1RE_1LF0RB_1RG0LD_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_01 : ~halts (TM_from_str "1RB0LF_1LC0LG_0RE0LD_1LC0LC_0LF0RD_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_0LE0RD_1RC0RC_0RF0LD_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE1LA_0RD0LC_1RA0LG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_1RE1RA_0LD0RC_1LA0RG_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RG1LD_1LE1LA_1LF0LC_1RA0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LG1RD_1RE1RA_1RF0RC_1LA0RB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE1RF_---0LG_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1RE_1LE1LF_---0RG_0LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE1LG_1LA0LE_0LC0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE1RG_1RA0RE_0RC0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LD1LA_1RF0RE_1LF1RE_1LG1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RD1RA_1LF0LE_1RF1LE_1RG1RC_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_0RD1LA_1RA1RA_0LE1LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_0LD1RA_1LA1LA_0RE1RG_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD1LC_1RA0LG_1RD0LE_0RB1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RD1RC_1LA0RG_1LD0RE_0LB1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LG0LD_0RD1LA_1RA0RF_0LE1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RG0RD_0LD1RA_1LA0LF_0RE1RC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_0RD1LA_1RA0RG_1RB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_0LD1RA_1LA0LG_1LB1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LB_0RF0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RB_0LF0RG_0RC0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_12 : ~halts (TM_from_str "1RB0LF_1LC1LF_0RF0LD_1LE1LB_1RA1RG_---0RE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RF_0LF0RD_1RE1RB_1LA1LG_---0LE_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_13 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RE1LE_1RA0LG_1RF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RD_0LE1RE_1LA0RG_1LF0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_14 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LA0LD_1LE1LG_0RF0LD_---0RA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RA0RD_1RE1RG_0LF0RD_---0LA_0LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5912_15 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE0LD_1RA0LC_0RF0LB_0RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE0RD_1LA0RC_0LF0RB_0LA0LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_16 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0LD_1LA0LF_0RA1RG_1RE0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE0RD_1RA0RF_0LA1LG_1LE0RC_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_17 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LB_1LE0LG_1LA0RE_1RD1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RB_1RE0RG_1RA0LE_1LD1RD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_18 : ~halts (TM_from_str "1RB0LF_1RC0LB_1LD1RF_1LE0LD_1RE0RA_0LG---_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1RD1LF_1RE0RD_1LE0LA_0RG---_0LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_19 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RG_1LE1RD_0RE1LB_0LE1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LG_1RE1LD_0LE1RB_0RE1LF_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_20 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD1RE_0RB1LE_1LA0RA_1LD1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0RD1LE_0LB1RE_1RA0LA_1RD1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_21 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_0LC0RD_0RC1RG_---1LB_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1RA_0RC0LD_0LC1LG_---1RB_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5912_22 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RA_1LG1LE_0RC0LA_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LA_1RG1RE_0LC0RA_1RA1LE_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_23 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LE_1RE1RA_1LA1LF_0LE0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0RE_1LE1LA_1RA1RF_0RE0LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5912_24 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1RC_1RE0LF_1LF---_0RC1LA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1LC_1LE0RF_1RF---_0LC1RA_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
