(* CTL7D_5329.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5329) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_00 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0RB_1LC1LG_1LB1LF_0LB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1LD0LB_1RC1RG_1RB1RF_0RB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LF_1RA1LB_0LB---_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE1RF_1LA1RB_0RB---_------") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RE1RG_1LB1RF_1RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LE1LG_1RB1LF_1LA0RG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RE1RG_1LB1RF_1RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LE1LG_1RB1LF_1LA1LF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_04 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LE1RA_0RC1RB_1LF---_0LG1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_0RE1LA_0LC1LB_1RF---_0RG1RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_05 : ~halts (TM_from_str "1RB0RD_1LC1RE_0RD1LB_---1RA_1LG0RF_1LC1LE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0LD1RB_---1LA_1RG0LF_1RC1RE_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_06 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RA1LB_---0RE_1RF0LE_1RA0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LA1RB_---0LE_1LF0RE_1LA0RC_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_07 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD---_1LE0LF_1RF0LD_1LD0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD---_1RE0RF_1LF0RD_1RD0LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_08 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0RA_1LE0LF_1RA0LD_1LD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD0LA_1RE0RF_1LA0RD_1RD0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_09 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LA1LD_0RB0LG_1RF1RG_0RB---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RA1RD_0LB0RG_1LF1LG_0LB---_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5329_10 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RD0LC_1LB1RA_1RD1RA_1LG0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0LD0RC_1RB1LA_1LD1LA_1RG0LD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LA0RF_---0RC_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RA0LF_---0LC_------") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RD0LB_0RA1RD_1LB0LB_1LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LD0RB_0LA1LD_1RB0RB_1RG---_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5329_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1LC_0RG0LE_1RD0LF_1LD1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1RC_0LG0RE_1LD0RF_1RD1LA_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_14 : ~halts (TM_from_str "1RB0RF_0LC0LD_1LE0RD_1RC1RG_1LF0LC_1RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_1RE0LD_1LC1LG_1RF0RC_1LA0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_15 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE0RD_1RC0RG_1LF0LC_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RE0LD_1LC0LG_1RF0RC_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_16 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE0RD_1RC1RG_1LF0LC_1RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RE0LD_1LC1LG_1RF0RC_1LA0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_17 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0LD_1RE0LC_1LD0RA_1LD1LF_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF0RD_1LE0RC_1RD0LA_1RD1RF_------") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_18 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LA1LD_0RB0LG_1RD1RB_---1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1RA1RD_0LB0RG_1LD1LB_---1LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_19 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LB_1LF1RB_1RA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE0RB_1RF1LB_1LA0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_20 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LC_0RA1RE_---1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RC_0LA1LE_---1LG_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_21 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RE1RD_1LE0LB_1RA1RC_1LB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LE1LD_1RE0RB_1LA1LC_1RB0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_22 : ~halts (TM_from_str "1RB0RF_1LC1RF_---1LD_0RE0LE_1RA1RB_0RG1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_---1RD_0LE0RE_1LA1LB_0LG1RG_0RB0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5329_23 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD1RF_1LE1LB_0LF0LD_1RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1LD1LF_1RE1RB_0RF0RD_1LA0LG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5329_24 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RA_1LB0LC_0LB0LD_1RA---_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD0LA_1RB0RC_0RB0RD_1LA---_------") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
