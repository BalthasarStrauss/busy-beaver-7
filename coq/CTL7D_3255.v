(* CTL7D_3255.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3255) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_00 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LE_0LC0RG_1LG0LF_1RA1LE_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0RE_0RC0LG_1RG0RF_1LA1RE_1LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_01 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RC_1LE1LD_1RB0LC_0RA1RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD1LC_1RE1RD_1LB0RC_0LA1LG_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_1RE0LC_0LD0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RD_1LE0RC_0RD0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_03 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RB_1LE0LB_1LF0LE_0LA1LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LB_1RE0RB_1RF0RE_0RA1RG_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_04 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RC_1LE1LD_0RF0LC_0RA1RF_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LC_1RE1RD_0LF0RC_0LA1LF_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3255_05 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RF_1RF1LE_1LB0LD_1RG0RC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LF_1LF1RE_1RB0RD_1LG0LC_1LA1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_06 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RE0LE_1RB0LD_1RG1RA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LE0RE_1LB0RD_1LG1LA_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_07 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RA_1LE1RG_1RG0LF_1LE0LE_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LA_1RE1LG_1LG0RF_1RE0RE_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_08 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LG_0LF0LE_0LC0LB_1RE1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RG_0RF0RE_0RC0RB_1LE1RD_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_09 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RA_0LC1LE_0LE0LF_1LB0RG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LA_0RC1RE_0RE0RF_1RB0LG_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_10 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1LF_0LF0LE_0RC1LB_1RG0LD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1RF_0RF0RE_0LC1RB_1LG0RD_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_11 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RC_1LE1LF_0LF1LE_1LA0LD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD1LC_1RE1RF_0RF1RE_1RA0RD_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3255_12 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RG_1LE1RA_0LF1LD_1RF0LC_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LG_1RE1LA_0RF1RD_1LF0RC_1LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_13 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1RF_0RE0RD_1LE1LF_0RA1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1LF_0LE0LD_1RE1RF_0LA1RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_14 : ~halts (TM_from_str "1RB0LA_0RC0LE_0RD1LC_1RE1RA_1LB1LF_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_0LD1RC_1LE1LA_1RB1RF_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_15 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_16 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RF_1LE1RG_1RC0LA_1LB0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_0RD1LF_1RE1LG_1LC0RA_1RB0LE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_17 : ~halts (TM_from_str "1RB0LA_0RC1RE_1RD0RA_0LE---_1RG1LF_1LE0LE_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1LD0LA_0RE---_1LG1RF_1RE0RE_0RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_18 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RE0LD_1LB0LG_1RG0RF_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LE0RD_1RB0RG_1LG0LF_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_1RE1RF_0RF1RB_0LB0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_1LE1LF_0LF1LB_0RB0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD0RD_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD0LD_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3255_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_---0RE_0RF1RC_1LF1RA_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_---0LE_0LF1LC_1RF1LA_0RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_22 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RG1LD_0LE1LA_1LF---_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_0LG1RD_0RE1RA_1RF---_0LG1LG_1LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_23 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RD0LB_1RF0LE_---1LA_1RG0LD_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LD0RB_1LF0RE_---1RA_1LG0RD_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3255_24 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1RF_1RG0LE_0LF0LA_0RD0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB1LF_1LG0RE_0RF0RA_0LD0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
