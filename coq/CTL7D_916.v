(* CTL7D_916.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 916) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_00 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA1LD_1RA1RE_---1LF_0LC0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA1RD_1LA1LE_---1RF_0RC0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_01 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RA_1LE0LG_1LF0LF_0LG0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LA_1RE0RG_1RF0RF_0RG0RE_1LG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_02 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LC_1RE0LE_1RF1LG_1LC0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RC_1LE0RE_1LF1RG_1RC0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_03 : ~halts (TM_from_str "1RB0RD_0LC0RF_0LD1LC_1RE0LD_1RA0RA_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_0RD1RC_1LE0RD_1LA0LA_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_04 : ~halts (TM_from_str "1RB0RD_0LC1LC_0LD1LC_1RE0LE_1RF0LG_1RB0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_0RD1RC_1LE0RE_1LF0RG_1LB0RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_05 : ~halts (TM_from_str "1RB0RD_0LC1RB_---1RD_1LE1RG_0LA0LF_1RG0LG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_---1LD_1RE1LG_0RA0RF_1LG0RG_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_06 : ~halts (TM_from_str "1RB0RD_0LC1RD_1LF0LD_1LE0RB_1RF0LG_0RA1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LD_1RF0RD_1RE0LB_1LF0RG_0LA1LE_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_07 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RA_1LE0LE_1RF0LD_1LF0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1LA_1RE0RE_1LF0RD_1RF0LG_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_08 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD1RE_0LE---_1LG1LF_1LG0LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD1LE_0RE---_1RG1RF_1RG0RE_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_09 : ~halts (TM_from_str "1RB0RD_0RC1LE_0LD1RF_1LE0LB_1RC1LD_0RA0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0RD1LF_1RE0RB_1LC1RD_0LA0LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_10 : ~halts (TM_from_str "1RB0RD_0RC1LE_0LD1RF_1RE0RG_1LB0LB_---1RA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0RD1LF_1LE0LG_1RB0RB_---1LA_0LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_11 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1RF_1RE1RD_0RC---_1LG0LF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1LF_1LE1LD_0LC---_1RG0RF_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_12 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LF1RA_1RE0LE_0RB1LG_0LD1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1RF1LA_1LE0RE_0LB1RG_0RD1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_13 : ~halts (TM_from_str "1RB0RD_1LC0LF_0LG1LD_1RA0LE_1RF0LF_1RD1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_0RG1RD_1LA0RE_1LF0RF_1LD1RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_14 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LG1LD_1RE0LC_1RF0RA_1LA---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RG1RD_1LE0RC_1LF0LA_1RA---_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_15 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RA0LD_1LE0RE_0LC0LB_0RC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0LA0RD_1RE0LE_0RC0RB_0LC1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_16 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_0LB0LE_1LD0LB_1RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_0RB0RE_1RD0RB_1LA0LG_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_17 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RF1RA_1RE0LE_0RB1LG_0LD1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1LF1LA_1LE0RE_0LB1RG_0RD1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_18 : ~halts (TM_from_str "1RB0RD_1LC1LB_1LF1LD_1RE0RF_---0RC_1RG0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1RF1RD_1LE0LF_---0LC_1LG0RB_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_19 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RF0LD_1RE1RB_1LB0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0LF0RD_1LE1LB_1RB0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_20 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RA1RF_1LB1LB_1RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LA1LF_1RB1RB_1LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_21 : ~halts (TM_from_str "1RB0RD_1LC1LG_---0LD_1LE1RA_1LF1LG_1RC0LE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_---0RD_1RE1LA_1RF1RG_1LC0RE_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_22 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RG_1LG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LG_1RG1LC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_23 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LB_0RE0LB_0RF0RG_0RB1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RB_0LE0RB_0LF0LG_0LB1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_916_24 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LA0LD_0LE0LB_1RF0LG_0RA---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RA0RD_0RE0RB_1LF0RG_0LA---_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
