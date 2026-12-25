(* CTL7D_810.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 810) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_00 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_1RF1LB_1LD0LB_0LD1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LA_1LF1RB_1RD0RB_0RD1LB_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD---_1LE1LG_0LF0LB_1RF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD---_1RE1RG_0RF0RB_1LF0LG_1LA0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_0LB0RA_1LB1LF_1LB0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_0RB0LA_1RB1RF_1RB0RA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_1RE1RA_1LB1LF_1LE0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_1LE1LA_1RB1RF_1RE0RB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RE_1LB0LD_1RA1LF_0LF0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LE_1RB0RD_1LA1RF_0RF0RD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1LB0RB_1LB0LF_1LE1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1LA_1RB0LB_1RB0RF_1RE1RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1LE1LE_1LF0LD_0RC0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1LA_1RE1RE_1RF0RD_0LC0RE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_07 : ~halts (TM_from_str "1RB0RG_1RC0LF_0LD1LF_1RE1LD_---0LC_1RA1LC_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0RD1RF_1LE1RD_---0RC_1LA1RC_1LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_08 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD---_0RE1LG_1LA1RG_1LG1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD---_0LE1RG_1RA1LG_1RG1RF_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_09 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0LD_1RE0LB_1LF1RA_0RG1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD0RD_1LE0RB_1RF1LA_0LG1RB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_810_10 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0LD_1RE1LG_0LB1RA_0LG---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD0RD_1LE1RG_0RB1LA_0RG---_0LB1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_11 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RE_1LB1RG_0LF---_1LG0LB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD0LE_1RB1LG_0RF---_1RG0RB_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_12 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1LE_1LB1RE_1RA0LB_1LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1RE_1RB1LE_1LA0RB_1RE0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_13 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1LE_1LB1RG_1RA0LB_1LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1RE_1RB1LG_1LA0RB_1RE0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_14 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1LF_1LD1RE_1RA0LB_1LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1RF_1RD1LE_1LA0RB_1RE0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_15 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1LF_1LD1RE_1RA1RC_1LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1RF_1RD1LE_1LA1LC_1RE0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_16 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RA_1LE0RB_0LB0LE_0RD1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1LA_1RE0LB_0RB0RE_0LD1RE_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_17 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RA_1LE0RB_0LB0LE_0RD1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1LA_1RE0LB_0RB0RE_0LD1RE_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_18 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RA_1LE0RB_0LB0LE_0RD1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1LA_1RE0LB_0RB0RE_0LD1RE_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_19 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RB_1LE0RE_0LF1LF_1RA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1LB_1RE0LE_0RF1RF_1LA0RE_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_20 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RE_1RC1LD_1RA1RF_1LB0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LE_1LC1RD_1LA1LF_1RB0RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_21 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD---_0LE0RA_1LF1LF_1LG0LE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD---_0RE0LA_1RF1RF_1RG0RE_0RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_22 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD---_1RE0RA_1LF1LF_1LG0LE_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD---_1LE0LA_1RF1RF_1RG0RE_0RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_23 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD---_1RE0RD_1LB1RC_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD---_1LE0LD_1RB1LC_1RG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_810_24 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LC_1RE1LF_0LF0RA_1RB1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0RC_1LE1RF_0RF0LA_1LB1RD_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
