(* CTL7D_1711.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1711) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_00 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_1LE1RD_0LA1LF_1RB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RE_1RE1LD_0RA1RF_1LB0RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_01 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD1LE_0LC0RA_1RF1LC_1RA0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD1RE_0RC0LA_1LF1RC_1LA0RE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_02 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RA_1LE0LE_1RF0LD_1RC0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LA_1RE0RE_1LF0RD_1LC0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_03 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0LD_1RE0LC_1LF0RA_---0LC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0RD_1LE0RC_1RF0LA_---0RC_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_04 : ~halts (TM_from_str "1RB0RG_1LC---_1RD0LD_1LE0RF_1RD0LG_0RC1RA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LD0RD_1RE0LF_1LD0RG_0LC1LA_1RF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1711_05 : ~halts (TM_from_str "1RB0RG_1LC---_1RD1RC_1LE1RE_0LA1LF_0LD1RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LD1LC_1RE1LE_0RA1RF_0RD1LA_1RD0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_06 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RF0LD_0RE0RE_1LA1RD_1RA1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0LF0RD_0LE0LE_1RA1LD_1LA1LC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1711_07 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LB1RD_1RA1LE_0RB0LF_1LD1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RB1LD_1LA1RE_0LB0RF_1RD1RG_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_08 : ~halts (TM_from_str "1RB0RG_1LC0RB_1RA0LD_0LE0LG_1LF0LB_0LB---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1LA0RD_0RE0RG_1RF0RB_0RB---_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1711_09 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_1LB0LG_0LF1RE_---1RG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_0LE0RD_1RB0RG_0RF1LE_---1LG_1RD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_1RA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_1LA1LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD1LB_0LE1LF_1RF0LC_0RA1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD1RB_0RE1RF_1LF0RC_0LA1LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD1LB_0RE1RB_1RF0LC_1RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD1RB_0LE1LB_1LF0RC_1LA1LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA1LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RD_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LD_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_15 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LG_1RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE0RC_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_17 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LC_1RA0RC_0LC0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_1RC0RC_1LA0LC_0RC0RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_18 : ~halts (TM_from_str "1RB0RG_1LC0RG_---0LD_0LE1LF_0RF0RG_1LG0LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_---0RD_0RE1RF_0LF0LG_1RG0RB_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_19 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1RD_0LB1LD_1RF1LB_---0RA_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1LD_0RB1RD_1LF1RB_---0LA_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_20 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1LD_1LE1LD_0LB0RC_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1RD_1RE1RD_0RB0LC_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_21 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LE1RB_0RE0LC_1RF0LB_0RA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0RE1LB_0LE0RC_1LF0RB_0LA0RA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_22 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LF1LD_1LA0LD_0LB1LE_0RA---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_1RF1RD_1RA0RD_0RB1RE_0LA---_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_23 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RB0LD_1LB1LG_0LF1RF_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_1LB0RD_1RB1RG_0RF1LF_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1711_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD1LD_0LE0LC_1RF1RB_0LA---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD1RD_0RE0RC_1LF1LB_0RA---_1LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
