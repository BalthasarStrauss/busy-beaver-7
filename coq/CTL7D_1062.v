(* CTL7D_1062.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1062) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_00 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD0RG_1LE0LA_0LB1LE_0LD---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0LD0LG_1RE0RA_0RB1RE_0RD---_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_01 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD1RA_1LE1LF_1LA---_1LD0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0LD1LA_1RE1RF_1RA---_1RD0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD1RG_1LE0RB_0LB0LA_0LE0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0LD1LG_1RE0LB_0RB0RA_0RE0RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_03 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA---_1LE0LB_1RB1LG_1LA1RE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA---_1RE0RB_1LB1RG_1RA1LE_0RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0LC_1LG0LE_0LC0LB_1LD0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0RC_1RG0RE_0RC0RB_1RD0LF_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_05 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0LE_---1RC_1RF1LC_1RG0RF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0RE_---1LC_1LF1RC_1LG0LF_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_06 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RA_0LC0LE_0LD1RD_1RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LA_0RC0RE_0RD1LD_1LG1LD_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_07 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RD_1RB0LE_1RA0LD_0RG0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LD_1LB0RE_1LA0RD_0LG0LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_08 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RD_1RG0LE_1RA0LD_1RC0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LD_1LG0RE_1LA0RD_1LC0LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_09 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RD_1RG0LE_1RA0LD_1RC0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LD_1LG0RE_1LA0RD_1LC0LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_10 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RE_1RG1LE_0RB0LA_1RD1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LE_1LG1RE_0LB0RA_1LD1RF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_11 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RF_0RE0LB_---1LF_0LA1RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LF_0LE0RB_---1RF_0RA1LG_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_12 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LC_0LE0RA_1LC0LG_0LD1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RC_0RE0LA_1RC0RG_0RD1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_13 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LC_0LG1LE_1LF0LA_0RB1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RC_0RG1RE_1RF0RA_0LB1LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_14 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LF_0LE0RE_1RA0LB_0LC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RF_0RE0LE_1LA0RB_0RC0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_15 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RC_1LA0LE_1LD0RA_0RG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LC_1RA0RE_1RD0LA_0LG0RE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_16 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RC_1LA0LE_1LD0RA_0RG0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LC_1RA0RE_1RD0LA_0LG0RE_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_17 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RC_1LE0LA_1RF1LD_0RG0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LC_1RE0RA_1LF1RD_0LG0LB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_18 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RF_1RE1LD_1RA0LE_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LF_1LE1RD_1LA0RE_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_19 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LC1RA_0LE1LA_0RA0LG_0RB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RC1LA_0RE1RA_0LA0RG_0LB1LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_20 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD0LD_1RE1LA_0RA0LC_0RG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD0RD_1LE1RA_0LA0RC_0LG1RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_21 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD0RD_1LA0LE_1RG1LA_0RC0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD0LD_1RA0RE_1LG1RA_0LC0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_22 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1LG_0RE0LE_1LF0LC_1LA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD1RG_0LE0RE_1RF0RC_1RA0LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_23 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1RE_1LE0LA_1LA1RA_0RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD1LE_1RE0RA_1RA1LA_0LG1LB_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1062_24 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1RE_1LE0LF_1LC0LA_0LE0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD1LE_1RE0RF_1RC0RA_0RE0LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
