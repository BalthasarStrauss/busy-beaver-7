(* CTL7D_713.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 713) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_0RE0LC_0LF1LB_0RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_0LE0RC_0RF1RB_0LG0RF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_0LB0LE_1RF1LG_1RA---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_0RB0RE_1LF1RG_1LA---_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_0LB1LC_1RA0LE_1RG---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_0RB1RC_1LA0RE_1LG---_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LA0LB_0RD0LD_0RG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RA0RB_0LD0RD_0LG1LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LA0LB_0RD0LD_1RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RA0RB_0LD0RD_1LG1LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LB0LF_1RE0LB_0RG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RB0RF_1LE0RB_0LG0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LB0LF_1RE1RB_0RG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RB0RF_1LE1LB_0LG0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE1LD_1LC0LC_0RA0LC_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE1RD_1RC0RC_0LA0RC_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG1LD_0LE0LF_1RA0LC_1RE1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG1RD_0RE0RF_1LA0RC_1LE1RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RG0LD_1LE1LD_1LA1LB_0RE0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LG0RD_1RE1RD_1RA1RB_0LE0LC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_1LE0RB_1RF---_0RA1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_1RE0LB_1LF---_0LA1RG_0RC1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0LE0LC_0LB0LG_0RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0RE0RC_0RB0RG_0LA0RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0LE0LC_0LB1LA_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0RE0RC_0RB1RA_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0LE0LC_0LB1LG_0RA1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0RE0RC_0RB1RG_0LA1LB_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0LE0LC_0LB1LG_1RC1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0RE0RC_0RB1RG_1LC1LB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_0RG0LB_1RB1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_0LG0RB_1LB1LD_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_1RG0LB_1RB1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_1LG0RB_1LB1LD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_1RG0LB_1RB1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_1LG0RB_1LB1LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_0LE0LB_1LF0LE_1LG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_0RE0RB_1RF0RE_1RG0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_0LE0LF_1RF---_1RA0LG_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_0RE0RF_1LF---_1LA0RG_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LD_0LF0LG_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RD_0RF0RG_1LA0RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LD_0LF0RB_1RA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RD_0RF0LB_1LA0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LG_1RB---_1RA1RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RG_1LB---_1LA1LF_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LG_1RB0LE_1RE---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RG_1LB0RE_1LE---_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_713_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LG_1RB0LE_1RE---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RG_1LB0RE_1LE---_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
