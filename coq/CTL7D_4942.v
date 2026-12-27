(* CTL7D_4942.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4942) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD0LC_0LE1LD_1RA1RB_1LG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD0RC_0RE1RD_1LA1LB_1RG1RF_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_01 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1RE0LB_0RA0LA_1LG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1LE0RB_0LA0RA_1RG---_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_02 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA0LF_1RG1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA0RF_1LG1LF_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_03 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1LA_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1RA_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_04 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_1LA1RG_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_1RA1LG_1LG0LA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1RE1LB_0RF0LE_1RG1LB_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1LE1RB_0LF0RE_1LG1RB_0LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_06 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1LE1LD_1LA0RE_1RG0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1RE1RD_1RA0LE_1LG0RB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_07 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1LE1LD_1LA1LF_0RG1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1RE1RD_1RA1RF_0LG1LB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_08 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE0LD_1LB0LC_0RA---_1LG0RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE0RD_1RB0RC_0LA---_1RG0LF_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_09 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LF0LD_0LE0LC_1LB1LE_0RA0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RF0RD_0RE0RC_1RB1RE_0LA0RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_10 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LC1LA_0RG0RE_0LB---_1LC0RF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RC1RA_0LG0LE_0RB---_1RC0LF_0RA1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4942_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE0LG_0RA1RB_0RE---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE0RG_0LA1LB_0LE---_0RC1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LC_1LE0RG_1RA1LD_---0RB_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LD0RC_1RE0LG_1LA1RD_---0LB_0RE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_13 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RF1LD_1LE0LC_1LC1RE_1LC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LF1RD_1RE0RC_1RC1LE_1RC0LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_14 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RF0LD_1LE1LB_0RA0LB_1RE0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LF0RD_1RE1RB_0LA0RB_1LE0LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_15 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RA_1LE1RC_0LA0LF_1LG0LD_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0LD0LA_1RE1LC_0RA0RF_1RG0RD_1LF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_16 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD0RG_1RE1RC_1LF1LA_0LB0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0LD0LG_1LE1LC_1RF1RA_0RB0RE_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_17 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD1RF_1LE0LA_1LC---_1LB0RB_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0LD1LF_1RE0RA_1RC---_1RB0LB_1RD1RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_18 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD1RE_1LB1LD_---1RA_0RA0LA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD1LE_1RB1RD_---1LA_0LA0RA_0RF0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_19 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LE_1RA0LC_1LC1LC_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RE_1LA0RC_1RC1RC_1LD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_20 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LB_1RA0LE_0LA0LC_1RG---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RB_1LA0RE_0RA0RC_1LG---_0LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4942_21 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LF_1LE0LD_1RA0LB_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RF_1RE0RD_1LA0RB_1LG0LB_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_22 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD1LG_1LE0RF_0LF0LE_1LC1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD1RG_1RE0LF_0RF0RE_1RC1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4942_23 : ~halts (TM_from_str "1RB1RF_1RC1RB_0RD1RG_1LE1LD_1LF0LF_0RA0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_0LD1LG_1RE1RD_1RF0RF_0LA0RE_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4942_24 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD---_0RG1LE_0LE1LA_1LE0RF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD---_0LG1RE_0RE1RA_1RE0LF_0RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
