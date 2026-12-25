(* CTL7D_051.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 51) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LE_1RF0LC_1LF0RF_0LC1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RE_1LF0RC_1RF0LF_0RC1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_051_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA1LD_0RB0RF_0RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LF_1RA1RD_0LB0LF_0LG1LC_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_051_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA1LD_0RB0RF_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LF_1RA1RD_0LB0LF_1LG1LC_---1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_051_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0LB_1LE0LA_1RF0LA_0RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0RB_1RE0RA_1LF0RA_0LA0LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RA_0LF0LC_1LA0RG_0LA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LA_0RF0RC_1RA0LG_0RA0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_051_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD1RG_1LE0LA_1RF0LA_0RA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD1LG_1RE0RA_1LF0RA_0LA0LE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LA_1LA0LE_1LC1LC_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RA_1RA0RE_1RC1RC_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_051_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LG_1LF1LE_0LB---_0RB0LC_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RG_1RF1RE_0RB---_0LB0RC_0LC1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_1LD1LD_0LF0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_1RA0RE_1RD1RD_0RF0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RC_0LC0LE_1RC1LD_1RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LC_0RC0RE_1LC1RD_1LB0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LC_---1LE_0RF0LA_1RA0LG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1RC_---1RE_0LF0RA_1LA0RG_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LC_---1LE_1RF0LA_1RA0LG_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1RC_---1RE_1LF0RA_1LA0RG_0LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD---_0RE0LE_1LA0RG_1LE0RA_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD---_0LE0RE_1RA0LG_1RE0LA_0RB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD---_1LA1LE_1RF1LD_1RF0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD---_1RA1RE_1LF1RD_1LF0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0LA_1LE---_1LD0LF_1RG1LF_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0RA_1RE---_1RD0RF_1LG1RF_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD---_1LE0RG_1LF1LA_1RD0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_0LD---_1RE0LG_1RF1RA_1LD0LA_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_16 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LC_---1LE_1RF0LA_0LF0RG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1RC_---1RE_1LF0RA_0RF0LG_1LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_17 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LC_---1LE_1RF0LA_1RA0RF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1RC_---1RE_1LF0RA_1LA0LF_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_051_18 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RD_1RE0LA_1RB1RF_1RD---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LD_1LE0RA_1LB1LF_1LD---_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_19 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD---_1LA0LE_1LA0LF_1LA0RA_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD---_1RA0RE_1RA0RF_1RA0LA_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_20 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD---_1LA0LE_1LA0LF_1LA0RA_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD---_1RA0RE_1RA0RF_1RA0LA_0LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_21 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0RA_1LE0RF_1LC1LA_1LD1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD0LA_1RE0LF_1RC1RA_1RD1LC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_22 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_1LB1RD_1RC1LA_---0LG_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RF_1LE0LD_1RB1LD_1LC1RA_---0RG_0RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_23 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1RD_1LA---_1RA0LA_1RG1RB_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1LD_1RA---_1LA0RA_1LG1LB_1LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_051_24 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LA0RD_1RC1RB_0LF1RG_0LC1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RA0LD_1LC1LB_0RF1LG_0RC1RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
