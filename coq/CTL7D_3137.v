(* CTL7D_3137.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3137) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_00 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB1RE_1RE0LB_0RG1RA_0LF0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB1LE_1LE0RB_0LG1LA_0RF0LB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_02 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0RF_1LE0RA_1LF0LF_1RC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD0LF_1RE0LA_1RF0RF_1LC0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_03 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LD0RB_1LE0RF_1LA0LB_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RD0LB_1RE0LF_1RA0RB_1RA0LC_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_04 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RA_1LE1RC_1RF1LD_1RD1RF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LA_1RE1LC_1LF1RD_1LD1LF_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_05 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA1RE_1RB1LE_1RF1LD_---0RA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RA1LE_1LB1RE_1LF1RD_---0LA_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_06 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA1RE_1RB1LE_1RF1LD_---0RA_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RA1LE_1LB1RE_1LF1RD_---0LA_1LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_07 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB0RF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_08 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1LC_1LE---_1RA1LF_1LG0RE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1RC_1RE---_1LA1RF_1RG0LE_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_09 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0LC_1RD1LE_1LC1RF_0RE0RA_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD0RC_1LD1RE_1RC1LF_0LE0LA_0RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_10 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LE1LD_1RE0LC_---1LB_1RG1RA_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RE1RD_1LE0RC_---1RB_1LG1LA_0LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD1LC_1LE---_0LF0LE_0RA0RB_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RD1RC_1RE---_0RF0RE_0LA0LB_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3137_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_0RF0LF_1LC1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_0LF0RF_1RC1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE1LD_0LE0RA_1RF0LD_0RE1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE1RD_0RE0LA_1LF0RD_0LE1LC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_14 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE0LD_1RA---_0RF0LB_1LG0LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE0RD_1LA---_0LF0RB_1RG0RF_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_15 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0LF_0RA1LF_0LG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0RF_0LA1RF_0RG---_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_16 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1LE0LE_1RF1LD_0LE0RA_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1RE0RE_1LF1RD_0RE0LA_0LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD1LB_1RA1RE_1LC0LF_0LC0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD1RB_1LA1LE_1RC0RF_0RC0LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_18 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LC_1LA0LE_0RC1RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RC_1RA0RE_0LC1LG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RF1LD_1RE0LC_0LA0LD_1LE---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LF1RD_1LE0RC_0RA0RD_1RE---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_20 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LF0LD_1RE0LC_1LD---_1RG0LF_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RF0RD_1LE0RC_1RD---_1LG0RF_0LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_21 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF1LD_1LA1LC_---0RF_1LC1RA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LF1RD_1RA1RC_---0LF_1RC1LA_1RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_22 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RG0LD_1LA1LC_1LF---_1LD0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LG0RD_1RA1RC_1RF---_1RD0LA_1RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3137_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LC0LD_1RF0LE_1LD1RC_1RA0RD_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RC0RD_1LF0RE_1RD1LC_1LA0LD_0LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3137_24 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD0LA_1LE0RF_1LB1RE_1RG1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD0RA_1RE0LF_1RB1LE_1LG1RE_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
