(* CTL7D_5919.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5919) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_00 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1LD_1LA1RD_0RF0LB_0RA0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1RD_1RA1LD_0LF0RB_0LA0LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_01 : ~halts (TM_from_str "1RB0RG_1LC1LD_---1RD_1RE0LB_1LG0RF_0RG1RF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_---1LD_1LE0RB_1RG0LF_0LG1LF_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_02 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LA0RD_1LC1LE_0LB---_1LD1RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RA0LD_1RC1RE_0RB---_1RD1LG_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RD1LE_1RF0LC_1LG1LF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1LD1RE_1LF0RC_1RG1RF_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RC0LD_1RA0LE_0RG0LF_0LF1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LC0RD_1LA0RE_0LG0RF_0RF1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LD_0LE1LF_0RB---_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RD_0RE1RF_0LB---_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LA0LD_1RA0LE_0RG0RF_0LF1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RA0RD_1LA0RE_0LG0LF_0RF1RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0LB0RC_0RA1RE_0LC1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_0RB0LC_0LA1LE_0RC1RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_08 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0RF_1LE0RC_0LE1RB_1LF0RA_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD0LF_1RE0LC_0RE1LB_1RF0LA_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_09 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RA_1LE0RE_0LF0RC_0LC0LA_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LA_1RE0LE_0RF0LC_0RC0RA_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RE_0RE0LD_1RA0LF_1RE1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LE_0LE0RD_1LA0RF_1LE1RB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_11 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD---_1LE0RD_0LE1RA_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_0RD---_1RE0LD_0RE1LA_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_12 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_0RE1LC_1RE0RA_---0LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_0LE1RC_1LE0LA_---0RG_1RE1RG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_13 : ~halts (TM_from_str "1RB1LA_0LC0RA_1LD1RC_1LG0LE_0LF0LD_0RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1RD1LC_1RG0RE_0RF0RD_0LG1RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_14 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RF0LE_1LE1RB_0RC0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RC0RA_0LF0RE_1RE1LB_0LC0LG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_15 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RF_1LE---_1LC0LA_1LF1RB_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LF_1RE---_1RC0RA_1RF1LB_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5919_16 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD---_1LE0RG_0RF0LE_0LC0RD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD---_1RE0LG_0LF0RE_0RC0LD_1LA1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_17 : ~halts (TM_from_str "1RB1LA_1LA1LC_---0LD_1RE0LC_0RF0LE_1RG1RB_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---0RD_1LE0RC_0LF0RE_1LG1LB_1RE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_18 : ~halts (TM_from_str "1RB1LA_1LC0LF_0RF0LD_0LE0LC_1LF1LD_0RB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_0LF0RD_0RE0RC_1RF1RD_0LB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_19 : ~halts (TM_from_str "1RB1LA_1LC1RB_0LD1LD_1RE0LG_0RB1RF_---1RD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_0RD1RD_1LE0RG_0LB1LF_---1LD_0LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5919_20 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RD_1RC0LA_1RF0LB_---0RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LD_1LC0RA_1LF0RB_---0LG_0LB0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_21 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LG_0LA0RA_1RA1RF_---0LC_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD0RG_0RA0LA_1LA1LF_---0RC_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_22 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RC_0LE1LF_---1LF_0LG1LA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1LC_0RE1RF_---1RF_0RG1RA_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_23 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RG_0RE1RD_1LF0RB_1LA0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LG_0LE1LD_1RF0LB_1RA0RB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5919_24 : ~halts (TM_from_str "1RB1LB_0RC0RB_1LD0LG_0LE---_1LF0LE_1LA1LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_1RD0RG_0RE---_1RF0RE_1RA1RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
