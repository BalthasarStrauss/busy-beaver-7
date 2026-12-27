(* CTL7D_5975.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5975) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_00 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_1LE1LF_1LA---_0LG1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_1RE1RF_1RA---_0RG1RA_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_01 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RD1LD_0LE1LF_0RA---_0LG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LD1RD_0RE1RF_0LA---_0RG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_02 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RF1LD_0LE1LA_0RC---_0RG1RG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LF1RD_0RE1RA_0LC---_0LG1LG_0RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RB1LD_0LE1LA_0LF---_0RG0RB_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LB1RD_0RE1RA_0RF---_0LG0LB_0LF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RF1LD_0LE1LA_1RF1RG_1LE---_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LF1RD_0RE1RA_1LF1LG_1RE---_0LE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RB0LD_1LE0LF_0RF1RC_1LG1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LB0RD_1RE0RF_0LF1LC_1RG1RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_06 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RB0LD_1RE1LA_1RA1RG_1RE1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LB0RD_1LE1RA_1LA1LG_1LE1LA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_07 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RA_0LE0LD_1LF1LG_1RE1LD_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD1LA_0RE0RD_1RF1RG_1LE1RD_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_08 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LB_---0LE_0RG0LF_1LE1LG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0RB_---0RE_0LG0RF_1RE1RG_0RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_09 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0RC_1LE1RC_1LF1LD_0LG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0LC_1RE1LC_1RF1RD_0RG0RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_10 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD0RB_0LG1LE_1LA0LF_1LA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_0RD0LB_0RG1RE_1RA0RF_1RA---_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_11 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA1LC_0RE1LD_---1RF_1RG0LD_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA1RC_0LE1RD_---1LF_1LG0RD_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LC_0RE1LA_---0RD_1LG1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RC_0LE1RA_---0LD_1RG1LG_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_13 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RA1LA_0LG1LE_1LF1LC_0RA---_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0LA1RA_0RG1RE_1RF1RC_0LA---_1LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_14 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LA0RB_1RF1LE_1LF1LD_1LG1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RA0LB_1LF1RE_1RF1RD_1RG1LC_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_15 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1LE_1LC1RE_1RA0RF_0RG0LC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD1RE_1RC1LE_1LA0LF_0LG0RC_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_16 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LA1RE_0RD1LE_1RF0LB_0RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RA_1RA1LE_0LD1RE_1LF0RB_0LA1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_17 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD1RC_1LE1LF_1RC1RC_0LG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD1LC_1RE1RF_1LC1LC_0RG1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_18 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_0RB1RE_1RG---_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_0LB1LE_1LG---_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_19 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RC_0LE1LF_1RG1RB_0LA1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LC_0RE1RF_1LG1LB_0RA1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_20 : ~halts (TM_from_str "1RB0LD_0RC1LF_0RD1RC_1LE0RC_1LB---_1LA0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_0LD1LC_1RE0LC_1RB---_1RA0RG_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_21 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0LF_1LC0LE_0RA1LD_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0RF_1RC0RE_0LA1RD_1LA1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_22 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LG1LA_---1RE_0RF0LG_0RB0RE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RG1RA_---1LE_0LF0RG_0LB0LE_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_23 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RG_0LA0LC_---0RF_0RG0LA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LG_0RA0RC_---0LF_0LG0RA_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5975_24 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LB0LE_1RC0LG_0LA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LC_1RB0RE_1LC0RG_0RA0LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
