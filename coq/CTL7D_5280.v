(* CTL7D_5280.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5280) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_00 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RF1LD_1RE1LF_---0RA_0LC1RC_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1LF1RD_1LE1RF_---0LA_0RC1LC_1LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_01 : ~halts (TM_from_str "1RB0RC_0LC0LG_1LD1LB_1RE1RG_---1RF_0RD1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_1RD1RB_1LE1LG_---1LF_0LD1LA_1RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_02 : ~halts (TM_from_str "1RB0RC_0LC0RF_0LD1LC_0LE0LC_1RF1LG_1RA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_0RD1RC_0RE0RC_1LF1RG_1LA0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_03 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LF_1RE1RA_1LC0LA_0RE0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RF_1LE1LA_1RC0RA_0LE0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE0LG_1LA1LB_1LC1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE0RG_1RA1RB_1RC1LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5280_05 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB1LG_0RA1RE_0RC1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB1RG_0LA1LE_0LC1RB_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5280_06 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB1LG_0RA1RE_1LE1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB1RG_0LA1LE_1RE1RB_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LB_0RE0LG_1RA---_1LD0RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RB_0LE0RG_1LA---_1RD0LG_0RA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_08 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD0RB_0LA1RE_---1RD_1RA1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD0LB_0RA1LE_---1LD_1LA1RG_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5280_09 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD0RB_1RE0RD_1LF0RF_0LA0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_0RD0LB_1LE0LD_1RF0LF_0RA0RF_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_10 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_1RE1RC_1LF1RF_1LG1LF_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_1LE1LC_1RF1LF_1RG1RF_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_11 : ~halts (TM_from_str "1RB0RD_1LC0LC_1LD1LB_1RE1LF_0RG1RA_0LF0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1RD1RB_1LE1RF_0LG1LA_0RF0LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_12 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE1LD_1LC0LB_---1RF_0RA1RE_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE1RD_1RC0RB_---1LF_0LA1LE_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_13 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA1LB_---0RE_1RG0LF_1RG1RC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA1RB_---0LE_1LG0RF_1LG1LC_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_14 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB0RG_1RE0LE_1LF1LE_1RB1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB0LG_1LE0RE_1RF1RE_1LB1RD_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_15 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA1LD_1RA1LF_0LG0LD_0LC0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LA1RD_1LA1RF_0RG0RD_0RC0RE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5280_16 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1RE0RB_1RA0LG_1RA0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RC_1LE0LB_1LA0RG_1LA0LD_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5280_17 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LD0LB_1LE0LB_1RF1RE_0RA0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RD0RB_1RE0RB_1LF1LE_0LA0LC_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5280_18 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD1LB_0RA1RC_1RG1RF_0LC0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD1RB_0LA1LC_1LG1LF_0RC0LD_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_0RF0LG_0LG---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_0LF0RG_0RG---_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_20 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD1LD_1RA0LB_---1RF_0RG1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1RD1RD_1LA0RB_---1LF_0LG1LA_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_21 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_0RA0LC_1RF---_1RD1RG_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RD0RB_0LA0RC_1LF---_1LD1LG_0RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_22 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD0RB_0RE1RA_1LF---_0LA1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD0LB_0LE1LA_1RF---_0RA1RB_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_23 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RF_0LA0LE_0LG1LD_0LB---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LF_0RA0RE_0RG1RD_0RB---_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5280_24 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1LF_1RC1LE_1LD0LB_0RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB1RF_1LC1RE_1RD0RB_0LA1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
