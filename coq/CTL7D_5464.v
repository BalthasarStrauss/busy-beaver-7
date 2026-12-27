(* CTL7D_5464.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5464) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_00 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0RD_0RC1RD_1LB0RC_0LA0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RE0LD_0LC1LD_1RB0LC_0RA0RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_01 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_0RB1LE_0RF0LF_1RG0LC_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_0LB1RE_0LF0RF_1LG0RC_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_02 : ~halts (TM_from_str "1RB---_1LC1RB_1RF1LD_1LA1LE_0LF0LC_0RG0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LF1RD_1RA1RE_0RF0RC_0LG0LG_0LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_03 : ~halts (TM_from_str "1RB---_1LC1RF_0RF1LD_1LE1LG_1LA1RC_0RB1RB_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LF1RD_1RE1RG_1RA1LC_0LB1LB_0RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RG1LE_0LF0LC_0LD0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RF0LD_0LG1RE_0RF0RC_0RD0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_05 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RB_0RC0LE_0LG0LF_1LB0LF_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LB_0LC0RE_0RG0RF_1RB0RF_0LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_06 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LE_1LC1RB_0RF0LF_1LG0RA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1RE_1RC1LB_0LF0RF_1RG0LA_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5464_07 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RB_0LE1RE_0RA1LB_0LD0LG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LB_0RE1LE_0LA1RB_0RD0RG_0RB0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_08 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LD_1RE0RC_0RF1RA_1LF1LG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0RD_1LE0LC_0LF1LA_1RF1RG_0RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LA0LE_1LB1LF_0LD0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1RA0RE_1RB1RF_0RD0RG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_10 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RB_0RB1LE_0LF1LA_1LF0LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LB_0LB1RE_0RF1RA_1RF0RG_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_11 : ~halts (TM_from_str "1RB---_1RC0RE_0LC1LD_1RA0LE_1LF0RA_1RD0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RC1RD_1LA0RE_1RF0LA_1LD0RG_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LF_0RB1LE_0LG1LC_0RG1RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RF_0LB1RE_0RG1RC_0LG1LB_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5464_13 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA1RD_---1LF_1LD1RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA1LD_---1RF_1RD1LG_1RE0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA---_0LE0RA_1LF1RE_0RE1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA---_0RE0LA_1RF1LE_0LE1RG_1RA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_15 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RF_1LE0RB_1RG0LA_0RD---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD1LF_1RE0LB_1LG0RA_0LD---_1RA1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5464_16 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1LE1RE_1RD0LA_0RB0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD1LF_1RE1LE_1LD0RA_0LB0LC_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5464_17 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RC_---0RF_0RC0RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LC_---0LF_0LC0LD_1LA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_18 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RA1RD_1LE1RD_0LG1LF_1RG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LA1LD_1RE1LD_0RG1RF_1LG1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_19 : ~halts (TM_from_str "1RB0LB_1LC1LF_---1LD_1LE1LG_1RE1RA_0LD0RE_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_---1RD_1RE1RG_1LE1LA_0RD0LE_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_20 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD1LG_0RE0LD_0RF0LC_1RA1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD1RG_0LE0RD_0LF0RC_1LA1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_21 : ~halts (TM_from_str "1RB0LC_0LC0RD_---1LA_0RE1RD_1LF0LG_1LE0RD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_---1RA_0LE1LD_1RF0RG_1RE0LD_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_22 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LG1LD_1LE1LF_0LF---_0RA1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_0RG1RD_1RE1RF_0RF---_0LA1RA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_23 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE1RG_0RC0LF_1LA1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE1LG_0LC0RF_1RA1RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5464_24 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LD_1LE0LF_1LA0RE_---0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1RD_1RE0RF_1RA0LE_---0RG_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
