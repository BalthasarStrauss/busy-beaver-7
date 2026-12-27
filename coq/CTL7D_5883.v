(* CTL7D_5883.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5883) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5883_00 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LA_0RE0RG_0LB1RF_0RD1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RA_0LE0LG_0RB1LF_0LD1LA_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_01 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD0LE_1LB0RC_1LG1LF_---1RB_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_0LD0RE_1RB0LC_1RG1RF_---1LB_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LD_0RE0LF_1RB0RB_1LG0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1RD_0LE0RF_1LB0LB_1RG0LC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_03 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LD_1LE0LA_1LF---_1LG0RF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD1RD_1RE0RA_1RF---_1RG0LF_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_04 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1LB_0RE0LF_---1RF_0RB1RG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1RB_0LE0RF_---1LF_0LB1LG_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG0LD_1LE1LA_0RF---_0RF0RB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RG0RD_1RE1RA_0LF---_0LF0LB_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE1LF_1LF0RG_0RB1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_0RE1RF_1RF0LG_0LB1RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_07 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_1LE1LF_0RA---_0LG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_1RE1RF_0LA---_0RG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5883_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD0LC_1RE0RF_0LG0LD_1RG---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD0RC_1LE0LF_0RG0RD_1LG---_0LD1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_09 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_0RD0LE_0RF1LG_1RE1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_0LD0RE_0LF1RG_1LE1LB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_10 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1RE1LE_0RF0LD_0RB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1LE1RE_0LF0RD_0LB0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_11 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RB0LD_1LE0LG_0RF---_1RA0RB_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LB0RD_1RE0RG_0LF---_1LA0LB_0LG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_12 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD0RB_0RG1LE_1LF1LB_---0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1RD0LB_0LG1RE_1RF1RB_---0RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_13 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RA_---1LE_1LG1RF_1RA0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LA_---1RE_1RG1LF_1LA0RB_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_14 : ~halts (TM_from_str "1RB0LC_1RC0LF_0RD1LE_1LC1RD_0LB1LA_0LG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_0LD1RE_1RC1LD_0RB1RA_0RG0LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_15 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RA_---0LE_1RA0LF_1LG1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1RD0LA_---0RE_1LA0RF_1RG1LE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_16 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1LE1LD_0RF0LF_0LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LE_1RE1RD_0LF0RF_0RA0LB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_17 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RA_---0LE_1LG1LF_0RD0RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LA_---0RE_1RG1RF_0LD0LA_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_18 : ~halts (TM_from_str "1RB0LC_1RC1RB_1RD0RG_0LE1LD_0RF1LF_1RA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1LD0LG_0RE1RD_0LF1RF_1LA0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_19 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RE0RA_1RA1RF_0RG---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1RD_0LE0LA_1LA1LF_0LG---_1LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_20 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_0RE0RG_1RB0LF_0RB1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1LD_0LE0LG_1LB0RF_0LB1RF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_21 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE0LD_0LA0LE_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_1RE0RD_0RA0RE_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_22 : ~halts (TM_from_str "1RB0LD_0LC0LA_0LG1LD_1LE1RF_1RD0LC_1LC0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RA_0RG1RD_1RE1LF_1LD0RC_1RC0LD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_23 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RD1LB_0RE1LA_1LD1RF_1RA1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RG_1LD1RB_0LE1RA_1RD1LF_1LA1LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5883_24 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RC0RD_1LE0RF_0LB1LG_0RA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RD_1LC0LD_1RE0LF_0RB1RG_0LA1LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
