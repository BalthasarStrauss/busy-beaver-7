(* CTL7D_3143.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3143) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3143_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_0RG0LE_0RC1LF_0LE1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_0LG0RE_0LC1RF_0RE1RF_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_01 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RB_1LG1LE_0RA0LF_1RC1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LB_1RG1RE_0LA0RF_1LC1LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_02 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RE_1RF1LA_---1RA_0RG1RA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LE_1LF1RA_---1LA_0LG1LA_1RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3143_03 : ~halts (TM_from_str "1RB0LA_1RC0RD_1RD0LF_1LE0RF_1RC1LE_0RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1LD0RF_1RE0LF_1LC1RE_0LG0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3143_04 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD0RD_1RG1LE_0RF0LA_---1LB_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD0LD_1LG1RE_0LF0RA_---1RB_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_05 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RC0RD_1RE1RF_1LF1LC_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RG_1LC0LD_1LE1LF_1RF1RC_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_06 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1LC_0RF1RE_1LC0RA_1RG1RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1RA1RC_0LF1LE_1RC0LA_1LG1LD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_07 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0RF_1LE0LD_1RF0LD_1RB0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0LF_1RE0RD_1LF0RD_1LB0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_08 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RG_0LE1LE_1LG1RF_0RD---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LG_0RE1RE_1RG1LF_0LD---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_09 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RB_1LE0RC_1LA0LC_0LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LB_1RE0LC_1RA0RC_0RG0RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_10 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RB_1LE---_1LF0LF_1RF1LC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LB_1RE---_1RF0RF_1LF1RC_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_11 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD0LD_1RE1LG_1LF0LA_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD0RD_1LE1RG_1RF0RA_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_12 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0RB_0LE0LG_1LA1LF_1LD---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LC_1RD0LB_0RE0RG_1RA1RF_1RD---_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_13 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD1RF_1LE0LD_1LA1LC_0RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_1LD1LF_1RE0RD_1RA1RC_0LA0LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_14 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RG0LD_1RE1LE_1RF0RA_0RE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0LG0RD_1LE1RE_1LF0LA_0LE1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_15 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LE0LD_1RE0LB_0RF0RG_0RA0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0RE0RD_1LE0RB_0LF0LG_0LA0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_16 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RE1LD_1LB1LC_---1RF_0RG0LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LE1RD_1RB1RC_---1LF_0LG0RB_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_17 : ~halts (TM_from_str "1RB0LB_1LC0LF_0RD1LB_1RA1RE_0RG1RC_0LC1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_0LD1RB_1LA1LE_0LG1LC_0RC1LC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_18 : ~halts (TM_from_str "1RB0LB_1LC0RA_1LG0LD_1LE1LB_1RF1LE_1LD0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1RG0RD_1RE1RB_1LF1RE_1RD0LE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_19 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LG0LD_1RA1LE_0LF---_1LC1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_0RG0RD_1LA1RE_0RF---_1RC1RB_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_20 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1LA1RC_0RA0RG_0RD1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF0RD_1RA1LC_0LA0LG_0LD1RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_21 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RE0LD_1LC0RG_---1RF_1LG1RA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_0LE0RD_1RC0LG_---1LF_1RG1LA_1LE1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_22 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD1LC_1RE1LA_1LC1RD_0RG1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD1RC_1LE1RA_1RC1LD_0LG1LE_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_23 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LE0LD_1LC0LD_1RA1LE_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RE0RD_1RC0RD_1LA1RE_0LE1LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3143_24 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0RA0LC_0LG1RF_0RD---_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE1RD_0LA0RC_0RG1LF_0LD---_1LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
