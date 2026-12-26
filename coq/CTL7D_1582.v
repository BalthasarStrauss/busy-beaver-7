(* CTL7D_1582.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1582) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_00 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LE_1LE0LD_0RB1LA_0RG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_0RD0RE_1RE0RD_0LB1RA_0LG1LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_01 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LG_0RA0LE_0LF1LC_1RD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_0RD0RG_0LA0RE_0RF1RC_1LD0LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_02 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LG_0RA0LE_0LF1LC_1RD0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_0RD0RG_0LA0RE_0RF1RC_1LD0LC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_03 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA0LE_1LE0LD_0RB1LA_0RG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA0RE_1RE0RD_0LB1RA_0LG1LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_04 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA1RF_1RE1LD_1RA0LE_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA1LF_1LE1RD_1LA0RE_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_05 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD0LD_0RE1LC_1LF0RA_1RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD0RD_0LE1RC_1RF0LA_1LG0RC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1582_06 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LA0RA_1RE1LF_1LA0LD_1RF0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_0RA0LA_1LE1RF_1RA0RD_1LF0RE_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1582_07 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LA0RF_0LE1LE_1LF1LD_1LA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_0RA0LF_0RE1RE_1RF1RD_1RA0LA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_08 : ~halts (TM_from_str "1RB1RD_1RC1RG_0RD0LF_1LE1RA_0RF0LE_1LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_0LD0RF_1RE1LA_0LF0RE_1RC1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_09 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0LG_---1LE_1LF0LF_1RG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA0RG_---1RE_1RF0RF_1LG0RE_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1582_10 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RC_1RE0RE_1LF0LC_0LF0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA0LC_1LE0LE_1RF0RC_0RF0RE_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_11 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA1LG_1LC0LE_---1LF_1RB0LD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA1RG_1RC0RE_---1RF_1LB0RD_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_12 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0LB_1RF0LE_0LC1LC_---0RA_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0RB_1LF0RE_0RC1RC_---0LA_0RF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_13 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0LD_1RE1LC_1RF---_1LG0RA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0RD_1LE1RC_1LF---_1RG0LA_0LC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_14 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RB_0RA0LE_1LE0LF_1LA0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LB_0LA0RE_1RE0RF_1RA0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_15 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RC_0RA0LE_0LD0LF_1LE1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LC_0LA0RE_0RD0RF_1RE1RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_16 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD1RB_0LE0LD_1RE0LF_1RA0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD1LB_0RE0RD_1LE0RF_1LA0LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_17 : ~halts (TM_from_str "1RB1RE_0LB0RC_0LD---_0RE0LF_1LF0RG_1RA0LD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_0RD---_0LE0RF_1RF0LG_1LA0RD_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_18 : ~halts (TM_from_str "1RB1RE_0LB0RC_0RD1RA_0LE0RC_1LF---_1LG1RF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_0LD1LA_0RE0LC_1RF---_1RG1LF_0LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_19 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA0LF_1LD1RG_0RC0LD_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA0RF_1RD1LG_0LC0RD_0RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_20 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA0LF_1LD1RG_1RB0LD_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA0RF_1RD1LG_1LB0RD_0RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_21 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA0RG_1LF0RD_1RA1LD_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA0LG_1RF0LD_1LA1RD_0RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_22 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA1LF_1LD0RF_1RA0RG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA1RF_1RD0LF_1LA0LG_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_23 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA1RA_1LF0RD_1RA0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA1LA_1RF0LD_1LA0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1582_24 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA1RA_1LF0RD_1RG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA1LA_1RF0LD_1LG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
