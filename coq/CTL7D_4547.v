(* CTL7D_4547.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4547) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_00 : ~halts (TM_from_str "1RB1LE_0LC1LD_1RC1LA_0RE1LB_1LF0RF_1RG0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RD_1LC1RA_0LE1RB_1RF0LF_1LG0RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LC0RD_0RA1LD_1LA0LA_---1RG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RC0LD_0LA1RD_1RA0RA_---1LG_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_02 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_1RG0LA_0LF1LE_1RB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_1LG0RA_0RF1RE_1LB1RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_03 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RE1LA_1RC1RG_1LA---_0RG0LF_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1LE1RA_1LC1LG_1RA---_0LG0RF_1RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RE_1LD0LE_1LE0LA_1RC1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LE_1RD0RE_1RE0RA_1LC1RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_05 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0RB_1LE0LC_1LA0LB_1LD0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0LB_1RE0RC_1RA0RB_1RD0RG_---0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4547_06 : ~halts (TM_from_str "1RB1LG_0LC1RA_0RC1RD_1RE---_0RF0RG_1LG0LC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_0LC1LD_1LE---_0LF0LG_1RG0RC_1RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_07 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RC_1LD0RB_1LF0LA_0RA1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LC_1RD0LB_1RF0RA_0LA1RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_08 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RA_0RC0LE_1LF0RE_0LD0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LA_0LC0RE_1RF0LE_0RD0LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_09 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LC1LD_1LA0LD_1RF1LE_0RF0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0RC1RD_1RA0RD_1LF1RE_0LF0LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_10 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA---_1LC0LD_0RE0RF_1LG0LC_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA---_1RC0RD_0LE0LF_1RG0RC_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4547_11 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RC1LD_1LB1LA_1LC0RA_1LG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RF_1LC1RD_1RB1RA_1RC0LA_1RG1LA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_12 : ~halts (TM_from_str "1RB1RE_0RC0LD_0LD---_0LE1LG_1RF1LD_0RA0LA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_0RD---_0RE1RG_1LF1RD_0LA0RA_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_13 : ~halts (TM_from_str "1RB1RF_0LC0RB_0RD1LC_0LG0LE_1LF1LD_1RA1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LB_0LD1RC_0RG0RE_1RF1RD_1LA1RD_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_14 : ~halts (TM_from_str "1RB1RF_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_15 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA1RF_---1LE_0RF0LE_1LG0RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RA1LF_---1RE_0LF0RE_1RG0LG_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_16 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LC1LD_1LE0LD_1LA---_0RF0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RC1RD_1RE0RD_1RA---_0LF0LG_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_17 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RA0LD_1LE1LB_1RC0RC_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0LA0RD_1RE1RB_1LC0LC_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_18 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA1LD_1LE1LC_0RB0LD_1RG1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA1RD_1RE1RC_0LB0RD_1LG1LB_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE0LD_0RB0RC_1LD0LC_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RE0RD_0LB0LC_1RD0RC_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_20 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LG1LD_1LE---_0RF0RA_1LB0RG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1RG1RD_1RE---_0LF0LA_1RB0LG_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_21 : ~halts (TM_from_str "1RB1RG_1LC---_1LG0RD_1RC1LE_0LF0LG_0RB0LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RG0LD_1LC1RE_0RF0RG_0LB0RE_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_22 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LB0RD_0RD1RE_1RC---_0LA0LF_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1RB0LD_0LD1LE_1LC---_0RA0RF_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4547_23 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB---_0LE0LB_0RF0LD_0RA0RA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB---_0RE0RB_0LF0RD_0LA0LA_1LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
