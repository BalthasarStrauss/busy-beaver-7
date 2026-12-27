(* CTL7D_2909.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2909) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_00 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD1RC_1LE0RE_1LG0LA_---0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD1LC_1RE0LE_1RG0RA_---0RE_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_01 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0LF_---0LE_1RF0RF_1LG1LA_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0RF_---0RE_1LF0LF_1RG1RA_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_02 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_03 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD1RB_0LE1LD_1LB0LA_---0RD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD1LB_0RE1RD_1RB0RA_---0LD_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_04 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LD0RA_1RG0LE_1LF1LE_1RC0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0RD0LA_1LG0RE_1RF1RE_1LC0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_05 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1RE0LG_1RF0RD_1LD1RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD---_1LE0RG_1LF0LD_1RD1LB_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_06 : ~halts (TM_from_str "1RB1LG_0LC0LA_0LF1LD_1RE1LC_1LB0RC_0RD1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_0RF1RD_1LE1RC_1RB0LC_0LD1LA_---0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_07 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LF1LD_0RE0LC_1LE1LC_0RG1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RF1RD_0LE0RC_1RE1RC_0LG1LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_08 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA1LD_0RE---_1LB0RE_0RG1LG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA1RD_0LE---_1RB0LE_0LG1RG_0RE0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_09 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LB1LA_0LE0LD_1RE1RF_1LC0RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1RB1RA_0RE0RD_1LE1LF_1RC0LF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_10 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF1RD_1LE0RB_1RF0LD_1LA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RF1LD_1RE0LB_1LF0RD_1RA0LE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_11 : ~halts (TM_from_str "1RB1LG_0RC0LA_0RD1RA_1LD1RE_0LA1RF_---1RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0LD1LA_1RD1LE_0RA1LF_---1LA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_12 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0RG_1RE0LB_1LF1RD_---1LA_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD0LG_1LE0RB_1RF1LD_---1RA_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_13 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_1LB0LF_1RD0RE_---1LA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD1LE_1RB0RF_1LD0LE_---1RA_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_14 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RA_0LE---_1LA1LF_0LA1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LA_0RE---_1RA1RF_0RA1RE_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_15 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1LA_1RE0RD_0LB0LE_1RC1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1RA_1LE0LD_0RB0RE_1LC1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_16 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RF_1LE0LE_0LA1LD_1LC1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LF_1RE0RE_0RA1RD_1RC1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_17 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RB_0RE0LA_---1LF_1LA1LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LB_0LE0RA_---1RF_1RA1RE_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_18 : ~halts (TM_from_str "1RB1LG_0RC1RG_1RD0LF_0RE0LG_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1LD0RF_0LE0RG_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_19 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RD0RC_1LE0LA_0RB0LF_1LD---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_1LD0LC_1RE0RA_0LB0RF_1RD---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_20 : ~halts (TM_from_str "1RB1LG_1LC---_0LD0LB_1LE0RE_1RF0RG_1LA0RE_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0RD0RB_1RE0LE_1LF0LG_1RA0LE_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_21 : ~halts (TM_from_str "1RB1LG_1LC---_1LF1RD_0RC1RE_1LF0RG_0LA0LC_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RF1LD_0LC1LE_1RF0LG_0RA0RC_0LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_22 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1LD_1RE0LA_0LC0RC_1RB1RD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LF1RD_1LE0RA_0RC0LC_1LB1LD_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_23 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF1LD_1LE1LC_1LF0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF1RD_1RE1RC_1RF0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2909_24 : ~halts (TM_from_str "1RB1LG_1LC0LF_---0LD_1LE1LD_0RF0LA_0RA1RF_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_---0RD_1RE1RD_0LF0RA_0LA1LF_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
