(* CTL7D_5757.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5757) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_00 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0LB_1LE1RD_1LF1LB_0LA---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD0RB_1RE1LD_1RF1RB_0RA---_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RB_1LE0LB_0RC1RF_0LD0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LB_1RE0RB_0LC1LF_0RD0RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_02 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LE_0LE0RC_0RA1LF_0LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0RE_0RE0LC_0LA1RF_0RG---_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_03 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RF_0LE1RE_---1LA_1RC1RF_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1RD0LF_0RE1LE_---1RA_1LC1LF_0RB0RA") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_04 : ~halts (TM_from_str "1RB0LG_0RC1LD_1RD1LC_1RE1RA_1LF---_0LC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1LD1RC_1LE1LA_1RF---_0RC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_05 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RC_1LE---_0RF1LF_1RA1LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LC_1RE---_0LF1RF_1LA1RG_0LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_0LE1LD_0RE0RB_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_0RE1RD_0LE0LB_0RA0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RB0LD_0RC1LE_0LF0LA_1RA---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0LB0RD_0LC1RE_0RF0RA_1LA---_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_08 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LA0LD_0RA1LE_---0LF_1RA1LA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RA0RD_0LA1RE_---0RF_1LA1RA_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RC1LD_1RE0LA_1RF1RB_1RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LC1RD_1LE0RA_1LF1LB_1LA1RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_10 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE0RD_---0LC_0LF0LA_1RA0RB_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RE0LD_---0RC_0RF0RA_1LA0LB_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_11 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RA_0RF0LE_1LC1RC_0RC1RA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LA_0LF0RE_1RC1LC_0LC1LA_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5757_12 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RG_1LE0RC_1RA0LF_1LC1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LG_1RE0LC_1LA0RF_1RC1RE_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_13 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RF_0RB0LE_1LA0RB_0LD0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LF_0LB0RE_1RA0LB_0RD0LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_14 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1RF_1RE1LD_1LE0LC_1RA---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1LF_1LE1RD_1RE0RC_1LA---_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_15 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB1RC_1LF0RE_1RB0RC_1LG---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB1LC_1RF0LE_1LB0LC_1RG---_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_16 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD---_1LE0LF_1LA1LE_0LE1RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1LD---_1RE0RF_1RA1RE_0RE1LA_0RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_17 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_0LF1LE_---0RF_0LG1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_0RF1RE_---0LF_0RG1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_18 : ~halts (TM_from_str "1RB0RA_0LB1RC_0LD---_1LF1RE_1RD1LA_1LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1LC_0RD---_1RF1LE_1LD1RA_1RA0RG_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_19 : ~halts (TM_from_str "1RB0RA_0LB1RC_1RD---_1LE0RG_1LA0LF_0RC0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1LC_1LD---_1RE0LG_1RA0RF_0LC0RE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_20 : ~halts (TM_from_str "1RB0RA_0LB1RC_1RD---_1LE1RG_1LA0LF_0RC0LE_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1LC_1LD---_1RE1LG_1RA0RF_0LC0RE_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_21 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_1LE0LB_1RF1RB_---1RA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_1RE0RB_1LF1LB_---1LA_1LF1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LC1RE_1LF0LG_1LA1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RE1RD_0RC1LE_1RF0RG_1RA1RB_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_23 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0LG_1LE---_0RF1LC_0RC1RF_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD0RG_1RE---_0LF1RC_0LC1LF_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5757_24 : ~halts (TM_from_str "1RB0RA_0RC1RA_1RD0LD_0LE1LB_0RB0LF_1LG---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LA_1LD0RD_0RE1RB_0LB0RF_1RG---_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
