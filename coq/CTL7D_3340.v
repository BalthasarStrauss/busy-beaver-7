(* CTL7D_3340.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3340) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_00 : ~halts (TM_from_str "1RB1RG_0LC0RG_0LD1LC_1RE0LA_0RF---_1RA0LD_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_0RD1RC_1LE0RA_0LF---_1LA0RD_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_01 : ~halts (TM_from_str "1RB1RG_0LC1LE_---1LD_1RE1LD_1LF0LB_1RA1RF_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_---1RD_1LE1RD_1RF0RB_1LA1LF_0RG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_02 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1LD_1RE0LC_1LC1RF_1LC1LG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD1RD_1LE0RC_1RC1LF_1RC1RG_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_03 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1LF_1RE0LC_1LC1RD_1RA0RD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD1RF_1LE0RC_1RC1LD_1LA0LD_1LF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_04 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_0LE1LC_1RG0LF_1LD1RD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RE_0RE1RC_1LG0RF_1RD1LD_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_05 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD1RA_1LB0LE_0LD0LF_1LD0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD1LA_1RB0RE_0RD0RF_1RD0LA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_06 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1LD_1RE0RA_1LF0RD_1LB0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1RD_1LE0LA_1RF0LD_1RB0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_07 : ~halts (TM_from_str "1RB1RG_1LC---_1LD0LD_1RE0LF_1LD0LC_1RG0RC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD0RD_1LE0RF_1RD0RC_1LG0LC_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_08 : ~halts (TM_from_str "1RB1RG_1LC---_1RG0LD_1RE0LC_1LF0LE_1RF0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LG0RD_1LE0RC_1RF0RE_1LF0RC_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0RD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0LD_1RE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_10 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LD_0LE0LC_1RE0RF_1RA---_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RD_0RE0RC_1LE0LF_1LA---_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_11 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE0LD_0LC0LF_1RA0RE_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LE0RD_0RC0RF_1LA0LE_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_12 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LD0LC_1RE0RB_1RD0RF_1LB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RD0RC_1LE0LB_1LD0LF_1RB1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_0LC0LF_1RA0RC_1RF1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE0RD_0RC0RF_1LA0LC_1LF1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0LD_0LB1LG_0LD0RF_1RA---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RA0RD_0RB1RG_0RD0LF_1LA---_0LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1RA0LC_1RF1LC_0RD1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LB0RD_1LA0RC_1LF1RC_0LD1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_16 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD1LC_1RF1LE_1RF0LE_0RA---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD1RC_1LF1RE_1LF0RE_0LA---_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_17 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LF0RD_0LD1LE_0LB---_0RA0LC_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1RF0LD_0RD1RE_0RB---_0LA0RC_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_18 : ~halts (TM_from_str "1RB1RG_1LC1LF_---0LD_0LE0LD_0LF0LA_1RF1LG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_---0RD_0RE0RD_0RF0RA_1LF1RG_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_19 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1RD1LB_1RF0RB_1RA1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_1LD1RB_1LF0LB_1LA1LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_20 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RB0LD_1RC0LC_0RF0RF_1RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LB0RD_1LC0RC_0LF0LF_1LA1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_21 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_0LE1RG_1RA0LD_0RA---_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_0RE1LG_1LA0RD_0LA---_0LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_22 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LC_1RF0LE_0LC0LE_1RG1LG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RC_1LF0RE_0RC0RE_1LG1RG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LE_1RF0LC_1LC0LD_1RA0RD_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RE_1LF0RC_1RC0RD_1LA0LD_1LD1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3340_24 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_0LE0LD_1RE1LC_1LD0RA_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_0RE0RD_1LE1RC_1RD0LA_0LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
