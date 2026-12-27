(* CTL7D_3035.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3035) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_00 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA0LA_0RG1RF_1LF0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA0RA_0LG1LF_1RF0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_01 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0LE_1LA0RB_1RB0LF_1RE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0RE_1RA0LB_1LB0RF_1LE1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_02 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LB1RD_0RE1LG_1LA1LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RB1LD_0LE1RG_1RA1RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_03 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RD_0RE1LG_1LA1RD_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LD_0LE1RG_1RA1LD_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_04 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD1RA_0RE1LF_1RG0LC_1LA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD1LA_0LE1RF_1LG0RC_1RA0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_05 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RB_1LF0RE_1RD---_1LC1LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0LB_1RF0LE_1LD---_1RC1RG_0LA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_0LF0RG_1LE1RF_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_0RF0LG_1RE1LF_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_07 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RB_1LA0LA_1LF1RF_0RG0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LB_1RA0RA_1RF1LF_0LG0RC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_08 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_1LA1LE_1LA0LA_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LD_1RA1RE_1RA0RA_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_09 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD---_1LE1LD_1LA1RE_0RA1RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD---_1RE1RD_1RA1LE_0LA1LG_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_10 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0RA_1LE1LD_0LA1LC_1RG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0LA_1RE1RD_0RA1RC_1LG1LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_11 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD0RA_1LE0LF_0LA1LE_1RF0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_0RD0LA_1RE0RF_0RA1RE_1LF0LA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_12 : ~halts (TM_from_str "1RB0LD_1LC---_1RD1RC_1LE1RG_0LA0LF_1LA1RC_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LD1LC_1RE1LG_0RA0RF_1RA1LC_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_13 : ~halts (TM_from_str "1RB0LD_1LC---_1RE0RA_0RC0LF_1LF1RC_1LG1LF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE0LA_0LC0RF_1RF1LC_1RG1RF_0RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_14 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1LD_0LC0LA_1LE1RF_1LC0RG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE1RD_0RC0RA_1RE1LF_1RC0LG_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_15 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE1LD_1LA0LA_---0RF_1RB0RG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LE1RD_1RA0RA_---0LF_1LB0LG_0RD1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_16 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA0LB_1LE1RA_1RA1LC_1RG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA0RB_1RE1LA_1LA1RC_1LG---_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_17 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0RD_1LA0LE_1LF1LA_1LD1LB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_---0LD_1RA0RE_1RF1RA_1RD1RB_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_18 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_1LF1LE_1RF1LA_---1RG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_1RF1RE_1LF1RA_---1LG_1RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_19 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LD0RE_1RA0LA_1RF---_1RA1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RD0LE_1LA0RA_1LF---_1LA1LG_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_20 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD---_1LE0RG_1RB1LF_0LB0RA_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1LD---_1RE0LG_1LB1RF_0RB0LA_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_21 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LD0RA_1LG1LE_---0RF_1RA0RC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_0RD0LA_1RG1RE_---0LF_1LA0LC_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RA_1LF1LE_1LG0LF_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LA_1RF1RE_1RG0RF_1RA0RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF1RG_0LC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF1LG_0RC0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3035_24 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RA_1LA1LE_0LG1LF_1RC0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1LD0LA_1RA1RE_0RG1RF_1LC0RD_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
