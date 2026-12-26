(* CTL7D_1154.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1154) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_00 : ~halts (TM_from_str "1RB0LG_1RC0LB_1RD1LG_1RE---_1LF0RA_0LA1LF_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1LD1RG_1LE---_1RF0LA_0RA1RF_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_01 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD1RD_1RF1LE_0LA0LC_1LB0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD1LD_1LF1RE_0RA0RC_1RB0LB_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_02 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LB0LA_0LD0LE_0RB1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD0LF_1RB0RA_0RD0RE_0LB1LB_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD1RG_0LE0RG_---1LF_0LD1LA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1LD1LG_0RE0LG_---1RF_0RD1RA_1LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_04 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RA_0RB0LE_0LA0LF_1LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LA_0LB0RE_0RA0RF_1RB1RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_05 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RE_1RE0LD_1LF0RF_1LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD0LE_1LE0RD_1RF0LF_1RB1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_06 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LA_1RE0LC_1RF0RD_0LB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RA_1LE0RC_1LF0LD_0RB0LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_07 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF0LD_1LE0RG_1RF---_1RA1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF0RD_1RE0LG_1LF---_1LA1LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_08 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LC_1RC---_1RA1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RC_1LC---_1LA1RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_09 : ~halts (TM_from_str "1RB0RA_1LC0LC_0LD0LB_1RE0RD_1RF1RA_0RB0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RC_0RD0RB_1LE0LD_1LF1LA_0LB0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LD_1LF1LG_1RB0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RE0RD_1RF1RG_1LB0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LF_1RB0LD_1LG---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RE0RF_1LB0RD_1RG---_1RC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF1RD_1RA1LE_0LG0LC_0LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF1LD_1LA1RE_0RG0RC_0RE0RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_13 : ~halts (TM_from_str "1RB0RA_1LC1LF_0LA1RD_0RG1LE_---0LF_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_0RA1LD_0LG1RE_---0RF_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_15 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_16 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_0LE0LB_1LC---_0LG1RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF1RD_0RE0RB_1RC---_0RG1LF_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_17 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0LA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1LD0RA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_18 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LE_1RE1LA_1LC0LE_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_0LD0RE_1LE1RA_1RC0RE_1LA1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_19 : ~halts (TM_from_str "1RB0RA_1RC1LB_0RD1LF_1LD1RE_0RG1RF_1RA0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_0LD1RF_1RD1LE_0LG1LF_1LA0RB_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_20 : ~halts (TM_from_str "1RB0RA_1RC1LE_1LD0RE_1LB0LD_0RF0LG_0LA1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RE_1RD0LE_1RB0RD_0LF0RG_0RA1LF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_21 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD0RA_1LE1LF_0LB0LG_1RC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_0LD0LA_1RE1RF_0RB0RG_1LC0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_22 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD1LC_---1LE_1RG0LF_1LE0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_0RD1RC_---1RE_1LG0RF_1RE0RE_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_23 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD---_1RE1RA_1LF0LG_1LD0LE_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1LD---_1LE1LA_1RF0RG_1RD0RE_0RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1154_24 : ~halts (TM_from_str "1RB0RB_0LC0RC_1RE1LD_1LB0LD_1RF---_1RA0RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LC_1LE1RD_1RB0RD_1LF---_1LA0LG_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
