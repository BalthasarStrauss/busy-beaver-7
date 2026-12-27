(* CTL7D_5800.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5800) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0LF_1LE1RB_1LC0RD_1LA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD0RF_1RE1LB_1RC0LD_1RA0RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RA_1LA1LF_0RF1RE_1LG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LA_1RA1RF_0LF1LE_1RG0LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_02 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD1RG_---0LA_1LF0LD_1LG1RB_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD1LG_---0RA_1RF0RD_1RG1LB_1LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_03 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RB_0LD1LA_---0LF_1LG1LF_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1LD0LB_0RD1RA_---0RF_1RG1RF_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD---_1RB1RE_0RB1LF_0LE0LG_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD---_1LB1LE_0LB1RF_0RE0RG_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RB_0RB0LA_1RC0LF_0RD0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LB_0LB0RA_1LC0RF_0LD0RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_06 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LA1RC_1RG1LE_0LF1RA_1RG1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1RA1LC_1LG1RE_0RF1LA_1LG1RB_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE1LC_1LG1RA_---0LD_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0RA_1RE1RC_1RG1LA_---0RD_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_08 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RD1RC_0RE1RA_1LF0RD_0LA1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LD1LC_0LE1LA_1RF0LD_0RA1RG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1RG_1LA0RE_0LG---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD0RC_1RE1LG_1RA0LE_0RG---_1LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_10 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD0RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_11 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RE0LD_0LE0LC_1RA1LB_---1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0LE0RD_0RE0RC_1LA1RB_---1LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0LC0RB_0RD0LG_1LE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_0RC0LB_0LD0RG_1RE0RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_13 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RF_1LE1RC_0LA0LE_0LE0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LF_1RE1LC_0RA0RE_0RE0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_14 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0LF_1RE0RG_0LA1RB_0RE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0RF_1LE0LG_0RA1LB_0LE1RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_15 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_1RE1LE_1LA---_1LG0RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LB_1LE1RE_1RA---_1RG0LA_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LG_1RE1RB_0LA---_1LC0RD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RG_1LE1LB_0RA---_1RC0LD_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_17 : ~halts (TM_from_str "1RB1LF_1RC1LG_1LD1RE_0RD0LC_1RF---_0RB0RF_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1RD1LE_0LD0RC_1LF---_0LB0LF_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_18 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_1LD0LE_1LB0RF_0RD---_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD0LC_1RD0RE_1RB0LF_0LD---_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_19 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0LG_0LD1RA_1LE0RF_---1RC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD0RG_0RD1LA_1RE0LF_---1LC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_20 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_1LE1LD_0RD1LF_0LF1RA_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD---_1RE1RD_0LD1RF_0RF1LA_0LB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_21 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_1LE1LD_0RD1LF_0LF1RA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD---_1RE1RD_0LD1RF_0RF1LA_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_22 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_1LE1LD_1LE1LF_0LF1RA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD---_1RE1RD_1RE1RF_0RF1LA_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_23 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_1LE1LF_0LC1RB_1RF0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_1RE1RF_0RC1LB_1LF0LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5800_24 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RD_1RE1RD_1LF1RE_0LA0LG_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LD_1LE1LD_1RF1LE_0RA0RG_0RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
