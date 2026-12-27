(* CTL7D_3675.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3675) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1LB1LF_1LD0RB_1RC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1RB1RF_1RD0LB_1LC0RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3675_01 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RD1LE_---0RC_0LF0RC_1RA1LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0LD1RE_---0LC_0RF0LC_1LA1RF_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_02 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LE_1RA0RA_0LF0LA_0RA---_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RE_1LA0LA_0RF0RA_0LA---_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_03 : ~halts (TM_from_str "1RB1LC_1LC---_0LA1LD_1RE0RA_0RG1RF_1RA1RE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0RA1RD_1LE0LA_0LG1LF_1LA1LE_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_04 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1RE0LG_---1RF_---1RA_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF1RD_1LE0RG_---1LF_---1LA_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3675_05 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LE1LA_0RF0LC_1RD1LE_---1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RE1RA_0LF0RC_1LD1RE_---1LG_0LC1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_1RB1LG_1LB0RF_1RB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_1LB1RG_1RB0LF_1LB1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_07 : ~halts (TM_from_str "1RB1LC_1LC1LG_0LE0LD_1RE0LA_0RF---_0RC1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_0RE0RD_1LE0RA_0LF---_0LC1LA_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_08 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LF0LD_1RE0LE_0RB0LG_1RA0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RF0RD_1LE0RE_0LB0RG_1LA0LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_09 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RF0LD_0RE1LC_1LA0LG_1RG1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1LF0RD_0LE1RC_1RA0RG_1LG1LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_10 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LA0LD_1LC0LG_---0RF_0RD1RF_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1RA0RD_1RC0RG_---0LF_0LD1LF_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_11 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LA0RD_1RB0LE_0LB0LC_1RD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RA0LD_1LB0RE_0RB0RC_1LD1LG_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_12 : ~halts (TM_from_str "1RB1LD_0LC---_1LD0LD_1RE0LC_0RF0RG_1LC0RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RD0RD_1LE0RC_0LF0LG_1RC0LA_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_13 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RB1LC_1RE1LB_0RB1RF_0RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1LB1RC_1LE1RB_0LB1LF_0LG1LA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_14 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RB1LC_1RE1LB_1LB1RF_0RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1LB1RC_1LE1RB_1RB1LF_0LG1LA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_15 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA0RF_1LE1LA_1LB1LD_1RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA0LF_1RE1RA_1RB1RD_1LG1LC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_16 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_1LB0LG_1LG0RF_1RD0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RC_1RD1LE_1RB0RG_1RG0LF_1LD0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3675_17 : ~halts (TM_from_str "1RB1LD_0RC0RD_0LD0RG_1LE0LD_1RF1LC_0RA1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_0RD0LG_1RE0RD_1LF1RC_0LA1LE_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_18 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD---_1LA0RF_1RF0LA_0LG0LE_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0LD---_1RA0LF_1LF0RA_0RG0RE_1RD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_19 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1LB1LE_0LA0LB_0RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RD1LF_1RB1RE_0RA0RB_0LG1LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_20 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_1LA0LA_0RF0RD_1RG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_1RA0RA_0LF0LD_1LG0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_21 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RB_1LA0LD_1LF1RC_1RB1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LB_1RA0RD_1RF1LC_1LB1RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_22 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RD0LB_0RG1RE_1LB---_0LA0LC_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LD0RB_0LG1LE_1RB---_0RA0RC_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_23 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RF0LD_1LE1LG_1LA0LB_1RB0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LF0RD_1RE1RG_1RA0RB_1LB0LC_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3675_24 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RE0RB_1RC0LD_0RB1LF_0LG---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0LE0LB_1LC0RD_0LB1RF_0RG---_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
