(* CTL7D_1065.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1065) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_00 : ~halts (TM_from_str "1RB1LE_0LC0LD_1RF1RD_1LA0LE_1LB1RG_1RA---_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RD_1LF1LD_1RA0RE_1RB1LG_1LA---_0LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_01 : ~halts (TM_from_str "1RB1LE_0LC0LG_0RF1RD_1LA0RC_1LB0LD_1RD---_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_0LF1LD_1RA0LC_1RB0RD_1LD---_0RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_02 : ~halts (TM_from_str "1RB1LE_0LC0LG_0RF1RD_1LA0RC_1LB1LA_1RD---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_0LF1LD_1RA0LC_1RB1RA_1LD---_0RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_03 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LF1RD_1LA0RC_1LB0RD_1RC---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_1RF1LD_1RA0LC_1RB0LD_1LC---_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_04 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RF1RD_1LA0RC_1LB0LD_1LD---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_1LF1LD_1RA0LC_1RB0RD_1RD---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_05 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RF1RD_1LA0RC_1LB0LD_1LD---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_1LF1LD_1RA0LC_1RB0RD_1RD---_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_06 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RF1RD_1LA0RC_1LB0RD_1LD---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_1LF1LD_1RA0LC_1RB0LD_1RD---_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_07 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RF1RD_1LA0RC_1LB1LA_1LD---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_1LF1LD_1RA0LC_1RB1RA_1RD---_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_08 : ~halts (TM_from_str "1RB1LE_0LC0RA_---1LD_1LA1LF_1RF0LD_0LG1RA_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LA_---1RD_1RA1RF_1LF0RD_0RG1LA_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_09 : ~halts (TM_from_str "1RB1LE_0LC0RC_0RF1RD_1LA1RB_1RD0LA_0LG0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_0LF1LD_1RA1LB_1LD0RA_0RG0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_10 : ~halts (TM_from_str "1RB1LE_0LC0RC_1LA1RD_1LE1RA_---1LF_1LA0LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1RA1LD_1RE1LA_---1RF_1RA0RG_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_11 : ~halts (TM_from_str "1RB1LE_0LC0RC_1LE1RD_1LE---_0RG0LF_1LB0LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1RE1LD_1RE---_0LG0RF_1RB0RA_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_12 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RA0LD_1RC1LC_1LG1LF_0LC0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LA0RD_1LC1RC_1RG1RF_0RC0RA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_13 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RE1RD_1LE---_0RG0LF_1LB0LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LE1LD_1RE---_0LG0RF_1RB0RA_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_14 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RG1RD_1LD0RA_0LF---_1LB0LA_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LG1LD_1RD0LA_0RF---_1RB0RA_1LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_15 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1LD_1LA1RD_0LF1LG_0RD0LF_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1RD_1RA1LD_0RF1RG_0LD0RF_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_16 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1LD_1LA1RD_0LF1LG_1LA0LF_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1RD_1RA1LD_0RF1RG_1RA0RF_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_17 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1LD_1LA1RD_1LB1LF_0LG0LA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1RD_1RA1LD_1RB1RF_0RG0RA_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_18 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1LD_1RA0LF_1RB0LD_1RB0LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1RD_1LA0RF_1LB0RD_1LB0RG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_19 : ~halts (TM_from_str "1RB1LE_0LC0RD_0RA1LA_1LC1RD_0LF0LC_---0LG_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_0LA1RA_1RC1LD_0RF0RC_---0RG_1LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_20 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LB_0RA1RE_1LF1RB_1LG1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA1RB_0LA1LE_1RF1LB_1RG1RB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_21 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LB_0RA1RE_1LF1RB_1LG1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA1RB_0LA1LE_1RF1LB_1RG1RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_22 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LD1LC_1RB1LA_1RF0LF_0LG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1RD1RC_1LB1RA_1LF0RF_0RG0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_23 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LD1LC_1RB1LA_1RF0LF_0LG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1RD1RC_1LB1RA_1LF0RF_0RG0RC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1065_24 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RD1LC_1RG1RA_1RD0LF_1RB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1LD1RC_1LG1LA_1LD0RF_1LB1RD_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
