(* CTL7D_5592.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5592) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_00 : ~halts (TM_from_str "1RB0LC_1LC---_1LE1LD_0RE0LF_1RA1RE_1RD0LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RE1RD_0LE0RF_1LA1LE_1LD0RG_0LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LE1LD_0LC---_0LF0LG_1RA0RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RE1RD_0RC---_0RF0RG_1LA0LG_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_0LC0LF_1RA1RE_1LA0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LB0RD_0RC0RF_1LA1LE_1RA0RG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_0LC0LF_1RA1RE_1LA1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LB0RD_0RC0RF_1LA1LE_1RA1RG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RF1RD_1LA1LD_0LG1RF_1RE0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LF1LD_1RA1RD_0RG1LF_1LE0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RG1LD_1LE1LA_1RB1LB_---0LD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LG1RD_1RE1RA_1LB1RB_---0RD_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RB0LD_1LE0LF_0RF1RC_1LG1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LB0RD_1RE0RF_0LF1LC_1RG1RA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_07 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_0RB1LA_1RA0RF_1RE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_0LB1RA_1LA0LF_1LE0LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_0RB1LA_1RA0RF_1RE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_0LB1RA_1LA0LF_1LE1LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RA1LD_1LE0LD_0RB0RG_1RE1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LA1RD_1RE0RD_0LB0LG_1LE1LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_10 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RA_0LE0LD_1LF1LG_0RG1LD_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD1LA_0RE0RD_1RF1RG_0LG1RD_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_11 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RA_---0LB_1LF1RG_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LA_---0RB_1RF1LG_0RA0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_12 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LA1RD_0RE0RB_1RG1RF_0RC---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RA1LD_0LE0LB_1LG1LF_0LC---_1RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA0LD_1LE0LB_0RA0LD_0RG---_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RA0RD_1RE0RB_0LA0RD_0LG---_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LE0LD_0LA0LF_---0LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LA_1RE0RD_0RA0RF_---0RE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_15 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0RA_---0LE_1RA0LF_1LG1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1RD0LA_---0RE_1LA0RF_1RG1LE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_16 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_1LE1LF_1RD---_0RB1LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_0LD1RC_1RE1RF_1LD---_0LB1RG_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_17 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA0RC_1RE1LF_1LC---_1LC0LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RA0LC_1LE1RF_1RC---_1RC0RG_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_18 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LG1LA_0LG1LE_0LF1LC_0RA---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0RG1RA_0RG1RE_0RF1RC_0LA---_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_19 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RF_0LE0RB_0RG1LF_0LA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LF_0RE0LB_0LG1RF_0RA0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_20 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RF_1LA0LB_0LG0RF_1LE1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LF_1RA0RB_0RG0LF_1RE1LC_---1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_21 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LD0RA_1RE1LE_1LD0LF_1LG1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_0RD0LA_1LE1RE_1RD0RF_1RG1RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_22 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RC_0RE0LA_1RF1RC_1LG---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1LC_0LE0RA_1LF1LC_1RG---_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_23 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RB1LE_1LF1LC_0LB---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LB1RE_1RF1RC_0RB---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5592_24 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_0RE1LE_0LA0LF_0RB1LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_0LE1RE_0RA0RF_0LB1RG_1RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
