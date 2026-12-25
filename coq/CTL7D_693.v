(* CTL7D_693.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 693) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_00 : ~halts (TM_from_str "1RB0RF_0RC0LC_0LD1LE_1LB1RD_1RA0LA_0RD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_0RD1RE_1RB1LD_1LA0RA_0LD1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_01 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD0LB_1LE1LD_1RA1RB_1RG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD0RB_1RE1RD_1LA1LB_1LG0LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_02 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD1RA_0LE1LG_1LF0RC_1LB0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD1LA_0RE1RG_1RF0LC_1RB0RD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_03 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA1RF_0LA1LE_1LD0RD_0LG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1RA1LF_0RA1RE_1RD0LD_0RG1LA_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_04 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA1RF_0LA1LE_1LD1LD_0LG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1RA1LF_0RA1RE_1RD1RD_0RG1LA_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_05 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA1RF_0LA1LE_1RD1LD_0LG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1RA1LF_0RA1RE_1LD1RD_0RG1LA_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_06 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_1LB0RE_0LC1LE_0RD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LA_1RB0LE_0RC1RE_0LD0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_07 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LC_1LE1RA_1LC1LE_0RG0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD0RC_1RE1LA_1RC1RE_0LG0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_08 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LC_1LE1RA_1LC1LE_1RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD0RC_1RE1LA_1RC1RE_1LG0LE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_09 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LC_1LE1RA_1LC1LE_1RG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD0RC_1RE1LA_1RC1RE_1LG0LE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_10 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RE_1LE0LG_0LA1LE_0LC---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LE_1RE0RG_0RA1RE_0RC---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_11 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RG_1RB0LC_1LG1RF_1LB---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LG_1LB0RC_1RG1LF_1RB---_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_12 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RA_1LB0LC_0RF0LD_1RC1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD1LA_1RB0RC_0LF0RD_1LC1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_13 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD---_1LE1LA_0RA1LD_0RA1RG_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD---_1RE1RA_0LA1RD_0LA1LG_1LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_14 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LF_0RE0RA_1LA0LF_0RG1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RF_0LE0LA_1RA0RF_0LG1RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_15 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0RD_1LE1LA_0RA1LD_0RG1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0LD_1RE1RA_0LA1RD_0LG1LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_16 : ~halts (TM_from_str "1RB0RF_0RC0LF_0LC1LD_1RE1LF_0RG1RA_1LD0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_0RC1RD_1LE1RF_0LG1LA_1RD0RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_17 : ~halts (TM_from_str "1RB0RF_0RC0LF_0LD1RA_1LE0LE_1RA0LB_1LB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_0RD1LA_1RE0RE_1LA0RB_1RB0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_18 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD---_0LE1RA_0LB1LE_1RG0LF_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD---_0RE1LA_0RB1RE_1LG0RF_0RG1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_19 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1RA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_20 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_21 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD1RG_0LE1LC_1LB1LE_1RC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD1LG_0RE1RC_1RB1RE_1LC0RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_22 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1LE_1LE---_1RA1LB_1RD1RA_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1RE_1RE---_1LA1RB_1LD1LA_0RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_23 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1RD_0LE---_1RF1LF_1RA0RB_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1LD_0RE---_1LF1RF_1LA0LB_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_693_24 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD0LE_1RE0LF_1LC1LB_1LA1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD0RE_1LE0RF_1RC1RB_1RA1LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
