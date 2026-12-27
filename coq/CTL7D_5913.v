(* CTL7D_5913.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5913) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_00 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_0RB---_0RA0LF_1LA0LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE1LD_0LB---_0LA0RF_1RA0RG_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_01 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_0RB---_0RB0LF_1LA1LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE1LD_0LB---_0LB0RF_1RA1RC_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_02 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_0RB---_0RB0LF_1LA1RA_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE1LD_0LB---_0LB0RF_1RA1LA_0RE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_03 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LF0LD_1LA0RC_0RC1RE_1LC0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RF0RD_1RA0LC_0LC1LE_1RC0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_04 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RB1LD_0RE0RA_1RG1RF_0RB---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LB1RD_0LE0LA_1LG1LF_0LB---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_05 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LC0RD_0RF1RE_1LB1RD_1RE---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RG_1RC0LD_0LF1LE_1RB1LD_1LE---_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_06 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RE_1RC0LE_0LF1LB_0RF1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LE_1LC0RE_0RF1RB_0LF1LC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_07 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1RC_1RE---_1LF1RC_0RF0LA_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1LC_1LE---_1RF1LC_0LF0RA_0RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_08 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RE_0RF0LC_1RF---_1RC0RD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA1LE_0LF0RC_1LF---_1LC0LD_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_09 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD1RC_1LE1LB_0LB0LE_0LA---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_0LD1LC_1RE1RB_0RB0RE_0RA---_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_10 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD1RC_1RE---_1LB0RE_0LE0LA_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD1LC_1LE---_1RB0LE_0RE0RA_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_11 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0LE_0LC---_1LF1LE_0LA0RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0RE_0RC---_1RF1RE_0RA0LB_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_12 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_1LF1LC_1RB---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_1RF1RC_1LB---_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_13 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1LG_0LE---_0RG1LF_0LA0LD_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1RG_0RE---_0LG1RF_0RA0RD_0LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_14 : ~halts (TM_from_str "1RB0LG_0RC1RD_0RD---_1RE0LG_0RF1RA_1LF1LA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_0LD---_1LE0RG_0LF1LA_1RF1RA_0LC0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_15 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0RC_1LE1RF_0LA0LB_0RD0LE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD0LC_1RE1LF_0RA0RB_0LD0RE_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_16 : ~halts (TM_from_str "1RB0LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_0LE1RD_1LE0RB_1RF0LC_0RA---_1RA0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_17 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0RD_1LA0LE_0RB---_0LD0LC_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0LD_1RA0RE_0LB---_0RD0RC_1LE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_18 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD0LB_---1LE_1LF1RF_1LC1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD0RB_---1RE_1RF1LF_1RC1RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_19 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0LA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_0RA1LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_20 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_0RE1LD_1RC0RA_1RA---_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0RC_0LE1RD_1LC0LA_1LA---_1RE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_21 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_1LB1LC_1LA---_0RB1LA_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_1RB1RC_1RA---_0LB1RA_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_22 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LD0LC_1RE0LF_1RF1RD_1LA0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_0RD0RC_1LE0RF_1LF1LD_1RA0LD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_23 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LF1LA_1RA1RE_1RF0RE_0LB1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RF1RA_1LA1LE_1LF0LE_0RB1RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5913_24 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LD0LC_0RE1LA_0RF1RE_1RB---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RD0RC_0LE1RA_0LF1LE_1LB---_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
