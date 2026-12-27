(* CTL7D_3469.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3469) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_00 : ~halts (TM_from_str "1RB0LE_0LC0RG_---1RD_1LC1RE_1LF0LB_1LA1LF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_---1LD_1RC1LE_1RF0RB_1RA1RF_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_01 : ~halts (TM_from_str "1RB0LE_0LC1RB_---1RD_0RE0LA_1LF1RG_1LA0RC_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LB_---1LD_0LE0RA_1RF1LG_1RA0LC_0RD0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LA_1LC0RE_1RF1RD_1RG1RB_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0RA_1RC0LE_1LF1LD_1LG1LB_0LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_0LA0LE_0RF1LD_1LD0RB_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LG_0RA0RE_0LF1RD_1RD0LB_1LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_04 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RE_0LA1LD_1RF1LG_1LD0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1RD1LE_0RA1RD_1LF1RG_1RD0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_05 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RG_0LA1LB_1RF0LD_1RC---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1RD1LG_0RA1RB_1LF0RD_1LC---_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_06 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RC_0LA1RF_1LA1LD_---0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LC_0RA1LF_1RA1RD_---0LG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_1LA1LD_1LF---_0LA0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LG_1RA1RD_1RF---_0RA0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_08 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0RF_1RE---_1LA0LF_1RC0LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0LF_1LE---_1RA0RF_1LC0RG_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3469_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LG_1RE1RA_0LF1RC_1RA1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RG_1LE1LA_0RF1LC_1LA1RF_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1LC1RC_1LG0LF_0RD---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1RC1LC_1RG0RF_0LD---_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_11 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_1LE0LE_1RB0LD_1RG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LF_1RE0RE_1LB0RD_1LG0LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_12 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1LE_1RE1LB_0RF1LG_1LA1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD1RE_1LE1RB_0LF1RG_1RA1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_13 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD0RG_1LB---_0RF0LF_1LG0LE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD0LG_1RB---_0LF0RF_1RG0RE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RB_1LE0RD_0LF0LB_0RC1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD1LB_1RE0LD_0RF0RB_0LC1RA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_15 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1RA_1LE1RG_0RD1LF_1LA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD1LA_1RE1LG_0LD1RF_1RA0RE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_16 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RG_1RE---_1LF1LA_1LG1LF_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LG_1LE---_1RF1RA_1RG1RF_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_17 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD0RG_1LE0RF_0RG1LA_1LG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD0LG_1RE0LF_0LG1RA_1RG1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA0RG_1LA0LA_1LD0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA0LG_1RA0RA_1RD0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_19 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0LG_1LA1LA_1LA0LA_1LF1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0RG_1RA1RA_1RA0RA_1RF1LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_20 : ~halts (TM_from_str "1RB0LE_1LC0LF_0RA1LD_1LB---_1LF0LG_1LG1RE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_0LA1RD_1RB---_1RF0RG_1RG1LE_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_21 : ~halts (TM_from_str "1RB0LE_1LC0LG_1LD1RD_1RF0RE_1RF0LF_0RB1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1RD1LD_1LF0LE_1LF0RF_0LB1RA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_22 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RG1LD_1RE---_1LA0RF_0LG1RE_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LG1RD_1LE---_1RA0LF_0RG1LE_1RB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_23 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RG1LD_1RE---_1LA0RF_0LG1RE_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LG1RD_1LE---_1RA0LF_0RG1LE_1RB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3469_24 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD0LD_0RE---_1LF0LG_1LA1LF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RD0RD_0LE---_1RF0RG_1RA1RF_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
