(* CTL7D_3559.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3559) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_00 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1LF_1RE0RD_0LC1RA_1LC0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD1RF_1LE0LD_0RC1LA_1RC0RG_1LF0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD---_1LF1LE_0LD1LE_1LG0LB_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD---_1RF1RE_0RD1RE_1RG0RB_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_02 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD1RB_1LA1LE_0LF0LD_1RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD1LB_1RA1RE_0RF0RD_1LB0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_03 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LC0RB_1LE1RD_1LF0LA_0LE1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RC0LB_1RE1LD_1RF0RA_0RE1RG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_04 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LE_0RA1LC_0LC0RA_0RG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RE_0LA1RC_0RC0LA_0LG1LE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_05 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD1LE_1RA0LE_1LG0LC_1RA---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD1RE_1LA0RE_1RG0RC_1LA---_0RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_06 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RB_1LE0LE_1RF0LD_0RA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LB_1RE0RE_1LF0RD_0LA0LD_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_07 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0RB_1LE0LD_1LF0LF_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RD0LB_1RE0RD_1RF0RF_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3559_08 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1LB_1LE0RC_0RB0LE_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RD1RB_1RE0LC_0LB0RE_1LG0RD_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_09 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_1LE0RF_0LA0LD_1LD1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_1RE0LF_0RA0RD_1RD1LA_0RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_1LE0LE_0RF0LD_0LA1LA_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_1RE0RE_0LF0RD_0RA1RA_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_11 : ~halts (TM_from_str "1RB1RG_0RC1LA_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RA_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_12 : ~halts (TM_from_str "1RB1RG_0RC1LA_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RA_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_13 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LA1RA_1LB1LE_1RF1LA_---0RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1RA1LA_1RB1RE_1LF1RA_---0LD_1LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_14 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_15 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1LD_0LE0LC_1RF0RB_0RA1RF_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD1RD_0RE0RC_1LF0LB_0LA1LF_0LE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_16 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RD0LC_1LE1RA_1RF1LF_0RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LD0RC_1RE1LA_1LF1RF_0LB0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_17 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LC_1RD1LB_0LF1LF_1RE1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RC_1LD1RB_0RF1RF_1LE1LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_1LE0LF_1LF1RE_1LA1LG_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_1RE0RF_1RF1LE_1RA1RG_1RC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3559_19 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LE_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RE_0LF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LB1LE_0RF0RC_1LD0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RB1RE_0LF0LC_1RD0RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_21 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RA0LD_0RE0LE_0LF0LC_1RD0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LA0RD_0LE0RE_0RF0RC_1LD0RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_22 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LD0LC_1RD0RE_1RF1RA_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RD0RC_1LD0LE_1LF1LA_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_23 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD1LA_1RE0RF_1RF1RD_0RA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD1RA_1LE0LF_1LF1LD_0LA1LE_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3559_24 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA1RD_---1RE_1LB0RB_1RE0LB_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0LA1LD_---1LE_1RB0LB_1LE0RB_0LC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
