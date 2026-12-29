(* CTL7D_6776.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6776) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF1LA_1LF1RE_0RB0LC_0RE1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RF1RA_1RF1LE_0LB0RC_0LE1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RE1LA_0LF1RE_0RB1LF_0LC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LE1RA_0RF1LE_0LB1RF_0RC0RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RD_0RF1RE_0RC---_1RC0LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LD_0LF1LE_0LC---_1LC0RC_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6776_03 : ~halts (TM_from_str "1RB0LG_1LC1RC_1LE0RD_1LF0RC_1LF---_1LA1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1RE0LD_1RF0LC_1RF---_1RA1RG_0LC0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6776_04 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RE_1RE0RG_1LF0RC_1LD1LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LE_1LE0LG_1RF0LC_1RD1RE_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_05 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RF_1LB0LE_1LA0LD_0RF1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD0LF_1RB0RE_1RA0RD_0LF1LC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_06 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD0RF_1RC0LE_1LA0LC_0RF1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD0LF_1LC0RE_1RA0RC_0LF1LC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_07 : ~halts (TM_from_str "1RB0LG_1RC0LE_0LD---_0RG1LB_1RF1LA_0RF1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_0RD---_0LG1RB_1LF1RA_0LF1LD_0RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6776_08 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RA_1LE0LC_0LG1LF_0LD---_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0LA_1RE0RC_0RG1RF_0RD---_1RB1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_09 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0RD_1LA1RD_1RD0RF_---0RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_0LD0LD_1RA1LD_1LD0LF_---0LE_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6776_10 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1RF0LE_1LF1RA_0LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LB_1LF0RE_1RF1LA_0RA0RC_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6776_11 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1RG_---0LE_1RG0LF_1LA0LC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1LG_---0RE_1LG0RF_1RA0RC_1LB0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_12 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD---_1RE0LE_1RA1LF_0LG1LF_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_1RD---_1LE0RE_1LA1RF_0RG1RF_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6776_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD0RA_1RE---_1RF0RA_1LG1LF_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1LD0LA_1LE---_1LF0LA_1RG1RF_1LE0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6776_14 : ~halts (TM_from_str "1RB0RA_0RC1RD_1RD---_1LE0RB_1RA0LF_1LG0RD_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LD_1LD---_1RE0LB_1LA0RF_1RG0LD_0RD1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_15 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RF_0LE1LC_1RA1RB_0RG---_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LF_0RE1RC_1LA1LB_0LG---_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6776_16 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LG0LD_0LE1LD_0LF1RG_0RB1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RG0RD_0RE1RD_0RF1LG_0LB1LD_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_17 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD1LB_1LG0LE_1RF0LE_0RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LD1RB_1RG0RE_1LF0RE_0LA0RD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_18 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RE1LD_0LE---_1LF1RB_1RA0LC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LE1RD_0RE---_1RF1LB_1LA0RC_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_19 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD---_0LE1RE_1LF1LB_1LA1LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD---_0RE1LE_1RF1RB_1RA1RG_0RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_20 : ~halts (TM_from_str "1RB0RA_1RC0RA_0LD0RD_0RA1LE_1LG0LF_1LC0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LA_0RD0LD_0LA1RE_1RG0RF_1RC0RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_21 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RC_0LF0LE_1LG0LC_1LA---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD1LC_0RF0RE_1RG0RC_1RA---_0RC0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_22 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0LF_1LE1LD_1RF0LC_---1RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LC_1RD0RF_1RE1RD_1LF0RC_---1LG_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_23 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RD0LC_1LE1LA_1LC0LF_1RG---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1LD0RC_1RE1RA_1RC0RF_1LG---_0LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6776_24 : ~halts (TM_from_str "1RB0RB_0LC0RC_0RG1LD_1LE0LF_1RD---_1LB0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LC_0LG1RD_1RE0RF_1LD---_1RB0RF_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
