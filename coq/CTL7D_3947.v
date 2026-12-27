(* CTL7D_3947.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3947) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3947_00 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RA_1LA1RF_1LA0LE_0RE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LA_1RA1LF_1RA0RE_0LE0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LE_0LC---_1LA0LC_1RF1RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1RE_0RC---_1RA0RC_1LF1LG_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_02 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1RD_1RF1LA_0RC0LD_1LG0RC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD1LD_1LF1RA_0LC0RD_1RG0LC_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_03 : ~halts (TM_from_str "1RB0LE_1LC0LG_1LD0RD_0LE1LD_1RF0LF_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1RD0LD_0RE1RD_1LF0RF_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_1LE1LF_1RC0RC_0LG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_1RE1RF_1LC0LC_0RG0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_05 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RE0LD_1RE0LF_1LA1RF_1LG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LE0RD_1LE0RF_1RA1LF_1RG0LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LF0LD_1RA0LF_0RC1RG_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0RF0RD_1LA0RF_0LC1LG_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LF0LD_1RA1LF_0RC1RF_1RA1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RF0RD_1LA1RF_0LC1LF_1LA1LG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1RD_0RG1LE_0LC0LB_1RA0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA1LD_0LG1RE_0RC0RB_1LA0LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_09 : ~halts (TM_from_str "1RB0LE_1LC1LD_---1LA_1LE0LD_1RF1LC_0RB0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_---1RA_1RE0RD_1LF1RC_0LB0LG_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_10 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LD0LC_0LE0RG_1RE0RF_1RA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_0RD0RC_0RE0LG_1LE0LF_1LA---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_11 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD0RD_0LE1LD_1RF0LF_0RB1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1RD0LD_0RE1RD_1LF0RF_0LB1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_12 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD0RD_0LE1LD_1RF0LF_0RB1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LD0LD_0RE1RD_1LF0RF_0LB1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_13 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RF0LD_1RE0RG_1LA0LE_1RC0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1LF0RD_1LE0LG_1RA0RE_1LC0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LG1LD_0RA0LC_1LA---_0RD1RA_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RG1RD_0LA0RC_1RA---_0LD1LA_1LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_15 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD0LC_0RE0RA_0RF1RC_1LB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD0RC_0LE0LA_0LF1LC_1RB1LF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_16 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RE_1RF1LA_1RD0LD_1LG0LC_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LE_1LF1RA_1LD0RD_1RG0RC_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_17 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_1LE1LE_1RF0LD_0LA1LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LG_1RE1RE_1LF0RD_0RA1RF_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_18 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LG_1LE1RF_0LA0LD_0RC0RF_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RG_1RE1LF_0RA0RD_0LC0LF_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_19 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RE_1LA1RB_0LF0LA_0LG1RF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LE_1RA1LB_0RF0RA_0RG1LF_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_20 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0LF_1LE1LD_1RF0LC_0LG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD0RF_1RE1RD_1LF0RC_0RG0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_21 : ~halts (TM_from_str "1RB0LE_1RC0LD_0RD1RF_1LD1RA_1RC0LA_0RE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_0LD1LF_1RD1LA_1LC0RA_0LE0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_22 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0RF_0LG0LE_---1LB_1RA0LF_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD0LF_0RG0RE_---1RB_1LA0RF_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_23 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1RG_0LE1LE_1RF1LD_0RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1LG_0RE1RE_1LF1RD_0LA0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3947_24 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0LG_1LA1RF_1LA0LA_0RG---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD0RG_1RA1LF_1RA0RA_0LG---_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
