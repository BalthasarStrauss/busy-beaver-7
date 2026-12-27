(* CTL7D_3404.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3404) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_00 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD1LD_1LA1LC_1LB1RF_1RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0RD1RD_1RA1RC_1RB1LF_1LA1LF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_01 : ~halts (TM_from_str "1RB0RG_1RC0RE_0RD---_1LE1LF_0RF0LD_1LG0LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0LD---_1RE1RF_0LF0RD_1RG0RF_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3404_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_0RE0LC_1LC1LA_1RA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_0LE0RC_1RC1RA_1LA0RF_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RE_---0LE_0LA1LF_1LG0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LE_---0RE_0RA1RF_1RG0RC_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RE_0LE---_1LA1LE_0RG1RG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD0LE_0RE---_1RA1RE_0LG1LG_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_05 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD---_1LF0LE_0LA1LD_1RG0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_0RD---_1RF0RE_0RA1RD_1LG0RD_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3404_06 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD0RA_1LE1RC_---0LF_1LC1LF_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD0LA_1RE1LC_---0RF_1RC1RF_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_07 : ~halts (TM_from_str "1RB0RG_1RC1RB_0LD0RD_1RE1LC_0LF0RA_1LA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_0RD0LD_1LE1RC_0RF0LA_1RA1RF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_08 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RE_1RA0LE_0RF0LD_0LC1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LE_1LA0RE_0LF0RD_0RC1LA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_09 : ~halts (TM_from_str "1RB1LA_0LA1LC_---0LD_1RE0LG_0LF1LA_1LD1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_---0RD_1LE0RG_0RF1RA_1RD1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_10 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_1RE0RD_0LF0LG_1LF0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_1LE0LD_0RF0RG_1RF0RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_11 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD1RC_0RE1LB_1LG0LF_0LD---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LG_1RD1LC_0LE1RB_1RG0RF_0RD---_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_12 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LF0RD_1LE0RE_1RF0LD_---0LA_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LG_1RF0LD_1RE0LE_1LF0RD_---0RA_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_13 : ~halts (TM_from_str "1RB1LA_0LC1LD_---1RD_1LE1RG_1RA0LF_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_---1LD_1RE1LG_1LA0RF_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3404_14 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_0RE1RA_1RF0LB_1LD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_0LE1LA_1LF0RB_1RD0LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_15 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD0RD_1RE0LG_1RF1RC_1LA---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD0LD_1LE0RG_1LF1LC_1RA---_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_16 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF1LG_---1RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF1RG_---1LG_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_17 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD1RG_0LE1RA_1LD0LA_1LE0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD1LG_0RE1LA_1RD0RA_1RE0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_18 : ~halts (TM_from_str "1RB1LA_1LB1RC_1RG1LD_0RD0LE_1RF0LC_0LA---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB1LC_1LG1RD_0LD0RE_1LF0RC_0RA---_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_19 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF1LA_---1LE_1LB0LC_1RG0RF_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_1RF1RA_---1RE_1RB0RC_1LG0LF_1RA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC0RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC0LG_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_21 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC1RE_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC1LE_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_22 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0LF_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0RF_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_23 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1RD_1LE1LD_1LA0LF_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1LD_1RE1RD_1RA0RF_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3404_24 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_0RA0LG_1LC1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_0LA0RG_1RC1LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
