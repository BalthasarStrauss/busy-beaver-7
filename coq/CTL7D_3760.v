(* CTL7D_3760.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3760) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_00 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD1RG_0LE0LD_1RF1LC_1RE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD1LG_0RE0RD_1LF1RC_1LE---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RA_0LB1LE_1LF1LA_1LE0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1LA_0RB1RE_1RF1RA_1RE0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_02 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD0LG_1RE1LA_1RF1RB_0LG---_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD0RG_1LE1RA_1LF1LB_0RG---_1RD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_03 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RE_1LB0LD_1RA---_0RG0LE_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0LE_1RB0RD_1LA---_0LG0RE_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_04 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RB_1LA0LE_0LA0LC_1RB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LB_1RA0RE_0RA0RC_1LB1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_05 : ~halts (TM_from_str "1RB1LG_1RC0RG_1RD1RF_0RE---_1LB0LF_1LA1RB_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_1LD1LF_0LE---_1RB0RF_1RA1LB_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_06 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0LG_0RE0RB_1LA1RA_---0LC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1LD0RG_0LE0LB_1RA1LA_---0RC_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_07 : ~halts (TM_from_str "1RB1LG_1RC1RB_1RD1RE_0RE---_1RF1RA_1LA1LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1LD1LE_0LE---_1LF1LA_1RA1RF_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_08 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1LE1RC_1LA0LE_0RB---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD0LB_1RE1LC_1RA0RE_0LB---_0RE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_09 : ~halts (TM_from_str "1RB1RA_0LC0LB_1RD1LD_1RE0RD_1LG0RF_1RD---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RB_1LD1RD_1LE0LD_1RG0LF_1LD---_1RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_10 : ~halts (TM_from_str "1RB1RA_0LC0LF_0LD1LB_1RE1RD_0RA---_0LG0RD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_0RD1RB_1LE1LD_0LA---_0RG0LD_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_11 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LF0LD_1LE1RF_1RA1LG_1LE0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RF0RD_1RE1LF_1LA1RG_1RE0RF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3760_12 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LE1LD_1LC0RG_1LF0RA_0RE---_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RG_1RE1RD_1RC0LG_1RF0LA_0LE---_1LE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_13 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD---_1RE0RA_1LE1LF_0LG1LF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD---_1LE0LA_1RE1RF_0RG1RF_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_14 : ~halts (TM_from_str "1RB1RA_0RC0LF_0RD0RF_1LD0LE_0LA1RE_0RG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_0LD0LF_1RD0RE_0RA1LE_0LG0LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_15 : ~halts (TM_from_str "1RB1RA_0RC0LG_0LD---_1RE0RA_0RF0LE_1RG1RD_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_0RD---_1LE0LA_0LF0RE_1LG1LD_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_16 : ~halts (TM_from_str "1RB1RA_0RC0RD_0LD1RB_0RE---_1LF0LE_1LG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_0RD1LB_0LE---_1RF0RE_1RG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_17 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LA_1LE1LD_0RA0LD_0RG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD0RA_1RE1RD_0LA0RD_0LG1LE_---0RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_18 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_0RG0RF_1LC1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_0LG0LF_1RC1LD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_19 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LD1LD_1RE0LF_0RD1LA_0LD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0RD1RD_1LE0RF_0LD1RA_0RD1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_20 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RA0LD_1RE0LF_0RD0RG_1LD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1LA0RD_1LE0RF_0LD0LG_1RD0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_21 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LE0LD_0LB1LB_1LF0RD_1RA---_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0RE0RD_0RB1RB_1RF0LD_1LA---_0RD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_22 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LF_1LC1LE_---0LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RF_1RC1RE_---0RG_0RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_23 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF0RG_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF0LG_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3760_24 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_1RF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_1LF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
