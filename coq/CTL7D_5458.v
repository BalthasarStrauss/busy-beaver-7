(* CTL7D_5458.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5458) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_00 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LA1LA_1RC1RF_1RB1LC_---1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_0RA1RA_1LC1LF_1LB1RC_---1LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_01 : ~halts (TM_from_str "1RB1LE_0LC1RF_---1RD_1RE0RC_1LA0LE_1LG0RF_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_---1LD_1LE0LC_1RA0RE_1RG0LF_1LC1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_02 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LA_0LE0RB_1LG1LF_0LG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0RA_0RE0LB_1RG1RF_0RG---_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RD_0LA0RB_1LF0RB_0LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LD_0RA0LB_1RF0LB_0RG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_04 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD0LA_1LA---_0LF0RA_0RA1LG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD0RA_1RA---_0RF0LA_0LA1RG_0LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_05 : ~halts (TM_from_str "1RB1LE_0RC1LE_0LD0RD_1LB1RD_0LF1LG_1RG---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_0RD0LD_1RB1LD_0RF1RG_1LG---_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_06 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0LG_1LA---_0LF1LE_0RA0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0RG_1RA---_0RF1RE_0LA0RF_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_07 : ~halts (TM_from_str "1RB1LE_1LC1RF_---0LD_1LE1LA_1RF1LB_1LB1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_---0RD_1RE1RA_1LF1RB_1RB1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_08 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RG_0RE1LA_1LC1LA_---1LB_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0LG_0LE1RA_1RC1RA_---1RB_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RA_0LG0LA_1RB0RF_0RE0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LA_0RG0RA_1LB0LF_0LE0RC_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5458_10 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0LG_---1LA_0LF1LC_0RA0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0RG_---1RA_0RF1RC_0LA0RF_0LB1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_11 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LC_1RA0LC_1RF0RE_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RC_1LA0RC_1LF0LE_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5458_12 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD1RD_0LF0RE_1LC0RG_1LA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_0RD1LD_0RF0LE_1RC0LG_1RA1LF_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_13 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RF_1LE1RE_0LC1RA_0LG0LF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LF_1RE1LE_0RC1LA_0RG0RF_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_14 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD1RE_1LB0LF_1RE0RA_1LG1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1RD1LE_1RB0RF_1LE0LA_1RG1RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_15 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LA1RC_1RG1LE_0LF1LB_1RG1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1RA1LC_1LG1RE_0RF1RB_1LG1RB_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_16 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD1RC_0RE1RB_1RF0LG_0LA1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1LD1LC_0LE1LB_1LF0RG_0RA1RF_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_17 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD1LE_1LB---_0LE1RA_1LA0RG_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD1RE_1RB---_0RE1LA_1RA0LG_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_18 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1LF_1LE1RG_0RF0LD_1LA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1RF_1RE1LG_0LF0RD_1RA0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_19 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LA1LD_1LE1RA_0RB0LB_0RD0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RA1RD_1RE1LA_0LB0RB_0LD0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5458_20 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE1LD_0LB0LD_1RA1RB_---1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE1RD_0RB0RD_1LA1LB_---1LG_1LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_21 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LD1RD_0RB0LE_---0LF_0LB0RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RD1LD_0LB0RE_---0RF_0RB0LG_1RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_22 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD0RC_0LA1LB_0RE0RD_1LG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD0LC_0RA1RB_0LE0LD_1RG0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_23 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RB_1LE0RD_1LA---_0LA0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LB_1RE0LD_1RA---_0RA0RD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5458_24 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RB_1LE0RD_1LA---_0LB0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LB_1RE0LD_1RA---_0RB0RD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
