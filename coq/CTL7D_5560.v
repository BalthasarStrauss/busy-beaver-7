(* CTL7D_5560.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5560) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_00 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RA_---0LE_1LG1LF_0RD0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LA_---0RE_1RG1RF_0LD0RB_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1RD1LF_1LE---_1LA0RE_1LG0LA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1LD1RF_1RE---_1RA0LE_1RG0RA_1RD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_02 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RC_0RE0LA_1RF0RD_1LG---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1LC_0LE0RA_1LF0LD_1RG---_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_03 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LF1LA_0RA1LE_1LG1LC_1RD0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_0RF1RA_0LA1RE_1RG1RC_1LD0LD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_04 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RB1LE_0LF1LC_0RD---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LB1RE_0RF1RC_0LD---_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_05 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RD0LB_1LF0RB_0RA1LA_---0LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LD0RB_1RF0LB_0LA1RA_---0RG_0RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_06 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RD0LE_0RA1LF_1LC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LB_0LD0RE_0LA1RF_1RC0RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_07 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RC_1LF1LC_0LA0RB_1LB0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA0LC_1RF1RC_0RA0LB_1RB0RG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RA_1LE---_0RB1LF_0LG1LE_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LA_1RE---_0LB1RF_0RG1RE_1LB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA1LG_---1LA_0RF1RE_1LB1LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA1RG_---1RA_0LF1LE_1RB1RG_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LG_0LD1RA_1LE0RF_0RB0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RG_0RD1LA_1RE0LF_0LB0LC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_1LF1LE_0LG1LA_1RC1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_1RF1RE_0RG1RA_1LC1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RE_0RB1LD_1LF0RF_---1LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1LE_0LB1RD_1RF0LF_---1RG_0LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LC1LD_0LE0RB_0RB1LF_0LA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RC1RD_0RE0LB_0LB1RF_0RA0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD1RG_1LE0LA_0LF0RD_0RA0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD1LG_1RE0RA_0RF0LD_0LA0LF_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RF_0RD0LE_0RA1LF_0LE0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LF_0LD0RE_0LA1RF_0RE0RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_16 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1RD_1LA0RB_1RA1LC_1LF0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LA1LD_1RA0LB_1LA1RC_1RF0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_17 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RD1LB_1LE1RG_1LC1LA_---0RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RF_1LD1RB_1RE1LG_1RC1RA_---0LG_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_18 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA0LF_1LF0LB_0RG0LE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA0RF_1RF0RB_0LG0RE_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RA_1LF0LB_0RG0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LA_1RF0RB_0LG0RE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_20 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_0LA0RB_1LF1LG_0RD0LE_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_0RA0LB_1RF1RG_0LD0RE_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_21 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RB_1LE1RA_0RG0LF_0LA0LA_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LB_1RE1LA_0LG0RF_0RA0RA_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_22 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0RG_1RE0LA_1LF0RD_1LA1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1LD0LG_1LE0RA_1RF0LD_1RA1RB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_23 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA1RG_1LA1LD_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA1LG_1RA1RD_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5560_24 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA1RF_0LD0RA_0LA1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LG_1RA1LF_0RD0LA_0RA1LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
