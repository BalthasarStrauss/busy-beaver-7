(* CTL7D_6350.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6350) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_00 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_1RA0LE_1LA0LG_1RB0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_1LA0RE_1RA0RG_1LB0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_01 : ~halts (TM_from_str "1RB1LB_0RC0RB_0RD1LE_1RE---_1LE1LF_0LC1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_0LD1RE_1LE---_1RE1RF_0RC1RG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6350_02 : ~halts (TM_from_str "1RB1LB_0RC0RB_0RD1LG_1LE0RF_0LE1RF_1RC---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_0LD1RG_1RE0LF_0RE1LF_1LC---_1RG1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_03 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE0RD_1RC1LE_0RB0LF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE0LD_1LC1RE_0LB0RF_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_04 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA0LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD0RA_1RE---_1RF1LA_1RA0RG_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RG0LD_1LA1LD_1RF1LG_---1RA_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0LG0RD_1RA1RD_1LF1RG_---1LA_0RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_06 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE0RG_0RC0LF_0RE0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0RB_1RE0LG_0LC0RF_0LE0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_07 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_1LG0LE_1LA1LF_0LC---_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_1RG0RE_1RA1RF_0RC---_0LC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_08 : ~halts (TM_from_str "1RB1LD_1LC1LG_1LB1RD_0LD1RE_0RF0RE_1LD1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_1RB1LD_0RD1LE_0LF0LE_1RD1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_09 : ~halts (TM_from_str "1RB1LD_1LC1RA_---1LA_0LE0RB_0LG0LF_0RA0RB_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_---1RA_0RE0LB_0RG0RF_0LA0LB_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_10 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RA1LA_0LE0RB_0LG1LF_1RG---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1LA1RA_0RE0LB_0RG1RF_1LG---_1RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_11 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD1RC_---1LE_1LF0RB_0RG0LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD1LC_---1RE_1RF0LB_0LG0RE_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_12 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1LG_1LF0RE_1RD1LF_0RB0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1RG_1RF0LE_1LD1RF_0LB0RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6350_13 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD0RB_1LF0LE_0LF0LD_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD0LB_1RF0RE_0RF0RD_0LC1RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_14 : ~halts (TM_from_str "1RB1LE_0LB1RC_1RD0RC_1RE0LA_1LF1LC_0RA0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1LC_1LD0LC_1LE0RA_1RF1RC_0LA0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_15 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA0LA_0LB0LG_0RC0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA0RA_0RB0RG_0LC0LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_16 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0RA_1LB0LF_0LF---_1LG1LA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0LA_1RB0RF_0RF---_1RG1RA_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_17 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_0LF1LE_1LG0LD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF1RE_1RG0RD_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_18 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD0LE_0RE0LF_1LF1LA_0LG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD0RE_0LE0RF_1RF1RA_0RG1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_19 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_---0LE_1LF0RE_0RG0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_---0RE_1RF0LE_0LG0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_20 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RG_0LE---_0LD1RA_0RB1RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LG_0RE---_0RD1LA_0LB1LG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_21 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_0LE---_1RA0LF_1LB1RF_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RA_0RE---_1LA0RF_1RB1LF_0LF0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_22 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD1RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_23 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RF0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LF0RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6350_24 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1LA0RE_0RF0RA_1LB---_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_1RA0LE_0LF0LA_1RB---_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
