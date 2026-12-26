(* CTL7D_2227.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2227) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RB_1LA0LF_0RD1LC_1LG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LB_1RA0RF_0LD1RC_1RG0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE---_1RF1LC_1LB---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE---_1LF1RC_1RB---_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_02 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RB_1LA1RB_0LF1LG_1LC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD1LB_1RA1LB_0RF1RG_1RC1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_03 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RG_1RE0LD_1LF0RG_---1LD_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD1LG_1LE0RD_1RF0LG_---1RD_0LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RG_1LE1RF_1RA1LA_1RE1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LG_1RE1LF_1LA1RA_1LE1LB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_05 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LE0RB_1LF1LD_0RG0LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD---_1RE0LB_1RF1RD_0LG0RG_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RD1LE_1LA0LA_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_0LD1RE_1RA0RA_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1RE1RD_1LF0LA_1RG0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD---_1LE1LD_1RF0RA_1LG0RE_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RB_0LE0LA_1RG1LA_0RG---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1LB_0RE0RA_1LG1RA_0LG---_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_09 : ~halts (TM_from_str "1RB0LE_1LC---_1LD0RC_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD0LC_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_10 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1LG1LF_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1RG1RF_0RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_11 : ~halts (TM_from_str "1RB0LE_1LC---_1LG1RD_0RF1LA_1RD0LD_1LC1RD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RG1LD_0LF1RA_1LD0RD_1RC1LD_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_12 : ~halts (TM_from_str "1RB0LE_1LC---_1RD1RC_1LA0RF_1LC0LA_1RG1RB_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LD1LC_1RA0LF_1RC0RA_1LG1LB_0RF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_13 : ~halts (TM_from_str "1RB0LE_1LC0LE_1RF1LD_0LE0RA_0RC1LB_---1RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RE_1LF1RD_0RE0LA_0LC1RB_---1LG_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_14 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RD0LB_1RE1RD_0RA0RC_0LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LD0RB_1LE1LD_0LA0LC_0RG0RA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_15 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LD1LD_1RE---_1LA0RF_0LG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0RD1RD_1LE---_1RA0LF_0RG1LE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_16 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA1RG_1LA0LF_1RF1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA1LG_1RA0RF_1LF1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_17 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RC1RD_1LA0RB_1LF1LB_1LD0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0LC1LD_1RA0LB_1RF1RB_1RD0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_18 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1RB_1RE1RE_1RC1LG_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF1LB_1LE1LE_1LC1RG_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_19 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RG0LD_1RA0LC_1RF1RG_1RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LG0RD_1LA0RC_1LF1LG_1LA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_20 : ~halts (TM_from_str "1RB0LE_1LC0RF_---0RD_1LE1RD_1LG1LF_1RD1LA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_---0LD_1RE1LD_1RG1RF_1LD1RA_1LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_21 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0LD_1RC0RD_0LC0LF_0RA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA0RD_1LC0LD_0RC0RF_0LA0RG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_22 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_1LE0RD_1LA0LB_1RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA1RD_1RE0LD_1RA0RB_1LG1LD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_23 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD0LC_0RE---_1LF0LG_1LA1LF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RD0RC_0LE---_1RF0RG_1RA1RF_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2227_24 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LB_0RA1RA_1RF1LF_0RA---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RB_0LA1LA_1LF1RF_0LA---_1RB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
