(* CTL7D_3400.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3400) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE1RB_1RA1LE_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE1LB_1LA1RE_0LE1LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_01 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LG_1RE0RC_0LF1RB_1LG1RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RG_1LE0LC_0RF1LB_1RG1LG_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_02 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_1RF1LB_1RD0LD_1LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_0RD---_1LF1RB_1LD0RD_1RG0RA_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_03 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD---_1RF1LB_1LC0LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD---_1LF1RB_1RC0RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_04 : ~halts (TM_from_str "1RB0RE_1RC0RE_1RD0LB_1RE0RC_1LF1RG_1LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1LD0RB_1LE0LC_1RF1LG_1RC0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_05 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD---_1LE1RE_1LF0LD_0RG0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD---_1RE1LE_1RF0RD_0LG0RE_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3400_06 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LF_0RF0LE_1RD0LD_0LC1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RF_0LF0RE_1LD0RD_0RC1LA_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_07 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1LD_1LE0LD_1RA1LG_0RG1RE_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_---1RD_1RE0RD_1LA1RG_0LG1LE_0RD0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3400_08 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA1RD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA1LD_0LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3400_09 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LD1LC_0RE1LG_0RA1RB_0LE0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1RD1RC_0LE1RG_0LA1LB_0RE0LC_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_10 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RE0RD_1LE---_0LF0RA_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LE0LD_1RE---_0RF0LA_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3400_11 : ~halts (TM_from_str "1RB0RF_0LC1RD_1RB1LC_1RE0RF_1LF1LC_1RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1LB1RC_1LE0LF_1RF1RC_1LG1RB_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_12 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_0RE1LA_1LF0RG_1LG1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_0LE1RA_1RF0LG_1RG1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_13 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD0LG_1LE1LC_1LA0LD_0RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1RD0RG_1RE1RC_1RA0RD_0LA0RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LD0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RD0RD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3400_15 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RF_1LE0LE_1RB0LD_1LG0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LF_1RE0RE_1LB0RD_1RG0RD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_16 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RD_1LE0LA_1LF0LD_1RA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0LD_1RE0RA_1RF0RD_1LA0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3400_17 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD---_1LE0LF_1LF1LD_1RA0LE_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD---_1RE0RF_1RF1RD_1LA0RE_1LF0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_18 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD---_1LE0RE_0LF1LE_1RA0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD---_1RE0LE_0RF1RE_1LA0RG_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_19 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0RA_0RD0LE_1LF---_1LG1LC_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0LA_0LD0RE_1RF---_1RG1RC_1LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_20 : ~halts (TM_from_str "1RB0RF_1LB1RC_0RF1LD_---0LE_1RC0LC_1LG1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_0LF1RD_---0RE_1LC0RC_1RG1LC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_21 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1RD_1LC1LE_1RA0LD_1RG0RE_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE1LD_1RC1RE_1LA0RD_1LG0LE_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_22 : ~halts (TM_from_str "1RB0RF_1LC0LB_---1LD_0LE0LD_0LF1LD_1RG0RA_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_---1RD_0RE0RD_0RF1RD_1LG0LA_1LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_23 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD0LB_1RE0RB_1RA0RD_1RD0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD0RB_1LE0LB_1LA0LD_1LD0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3400_24 : ~halts (TM_from_str "1RB0RF_1LC0LD_---0LD_1RE0LE_0RF1LB_1LG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_---0RD_1LE0RE_0LF1RB_1RG1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
