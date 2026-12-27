(* CTL7D_4958.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4958) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4958_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0RG_1LA0LF_1LD1LC_0LA1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD0LG_1RA0RF_1RD1RC_0RA1LB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RD_1LA1RG_1LF1LC_1RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LD_1RA1LG_1RF1RC_1LA0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_02 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RA0RD_1RE1RG_1LF1LF_0LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LA0LD_1LE1LG_1RF1RF_0RA0RF_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_03 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RG1LD_---1LA_1LF1LA_0RB1LC_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LG1RD_---1RA_1RF1RA_0LB1RC_1RB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_04 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RG1LD_---1LA_1LF1LA_0RB1LC_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LG1RD_---1RA_1RF1RA_0LB1RC_1RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4958_05 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RE1LD_1LB0RG_1LB1RF_0RE1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LE1RD_1RB0LG_1RB1LF_0LE1LG_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4958_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_0LE0LD_1RC0LG_1LA---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF0RD_0RE0RD_1LC0RG_1RA---_1LB0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LE0RE_1LA0LF_1LE1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RE0LE_1RA0RF_1RE1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_08 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE0LD_1LC0LG_1RF0LC_0RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1RE0RD_1RC0RG_1LF0RC_0LA0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LD0LB_0RE0LC_1RF1LG_0RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RD0RB_0LE0RC_1LF1RG_0LA0LG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA0LA_1RD1LG_0RE0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA0RA_1LD1RG_0LE0RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA0RG_1RD0LE_1LB1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA0LG_1LD0RE_1RB1LE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1LA_1RD1LG_0RE0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1RA_1LD1RG_0LE0RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_0RG1RC_1LA0LA_1LD---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_0LG1LC_1RA0RA_1RD---_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_1RG1RC_1LA0LA_1RB---_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_1LG1LC_1RA0RA_1LB---_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_1RG1RC_1LA0LA_1RB---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_1LG1LC_1RA0RA_1LB---_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LF1LD_1LE0RD_1LA0LB_0LG1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RF1RD_1RE0LD_1RA0RB_0RG1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_17 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LF1LD_1LE0RD_1LA0LB_0RG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RF1RD_1RE0LD_1RA0RB_0LG1LD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_18 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RD1LA_1RG1RE_1RF1LA_0RD0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_0LD1RA_1LG1LE_1LF1RA_0LD0RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4958_19 : ~halts (TM_from_str "1RB0LE_1LC1LF_0LD1LC_1RE0LB_0RB0RG_1RG---_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_0RD1RC_1LE0RB_0LB0LG_1LG---_1LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_20 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LG0LD_1LE0RB_1RF0LC_0RA0RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RG0RD_1RE0LB_1LF0RC_0LA0LF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_21 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LB1LA_1RF0LC_1RE1LF_---1RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RB1RA_1LF0RC_1LE1RF_---1LG_1RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4958_22 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_0RE1RF_1LC0RF_1RG---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RC_0LE1LF_1RC0LF_1LG---_0RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4958_23 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_1LF1RE_1LG0RF_1RE0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RC_1RF1LE_1RG0LF_1LE0RC_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4958_24 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LB_0RA0LC_1RF0RB_0RD1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RB_0LA0RC_1LF0LB_0LD1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
