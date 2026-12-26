(* CTL7D_1913.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1913) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RB_1RC1LE_0LF0LD_1RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LB_1LC1RE_0RF0RD_1LB0RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RF_1RA0LE_0LF1LC_1RD1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LF_1LA0RE_0RF1RC_1LD1RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LG_0RE1LG_1LE1RA_---1LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD0RG_0LE1RG_1RE1LA_---1RG_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1913_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0RF_0LE---_0LA1LE_1RG1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD0LF_0RE---_0RA1RE_1LG1RB_1LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1LA_1LE1LG_1RF0LE_1LC1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD1RA_1RE1RG_1LF0RE_1RC1LC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_05 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LE_1LE0LD_1RA0RG_1LF1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_0RD0RE_1RE0RD_1LA0LG_1RF1RC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_06 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LG_1LE0LD_1RA---_1LF1LC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_0RD0RG_1RE0RD_1LA---_1RF1RC_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_07 : ~halts (TM_from_str "1RB1RF_1RC0RB_0RD1LD_1LE0RF_1LA---_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_0LD1RD_1RE0LF_1RA---_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_08 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD0LE_1RA0LC_1LC1LC_0RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD0RE_1LA0RC_1RC1RC_0LD1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_09 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD0LE_1RA0LC_1LC1LC_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD0RE_1LA0RC_1RC1RC_0LD1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1913_10 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD0RG_0LA0LE_0LF0RA_1LF1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD0LG_0RA0RE_0RF0LA_1RF1RC_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1913_11 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD1LE_---0LC_1RA1LF_1RG0LF_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD1RE_---0RC_1LA1RF_1LG0RF_1LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_12 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0LG_1LE0LE_1LF1LD_1RA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1LD0RG_1RE0RE_1RF1RD_1LA0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1913_13 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RA_1LE0LD_1RC0LD_0RG0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1LD0LA_1RE0RD_1LC0RD_0LG0RF_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1913_14 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0LG_0RF1LE_0LD1LF_1RA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0RG_0LF1RE_0RD1RF_1LA0RE_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_15 : ~halts (TM_from_str "1RB1RF_1RC0RC_0RD0LE_1LD1RC_1LF0LA_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_0LD0RE_1RD1LC_1RF0RA_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_16 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LF_0LE0LD_1RE1LC_1RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0RF_0RE0RD_1LE1RC_1LC1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_17 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LG_0LE0LD_1RE0LA_0RA---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0RG_0RE0RD_1LE0RA_0LA---_1RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_18 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0RF_1RC1LE_---0LF_1LG1LD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0LF_1LC1RE_---0RF_1RG1RD_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_19 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD0RG_1RE0RA_1LA0LE_---1LE_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1LD0LG_1LE0LA_1RA0RE_---1RE_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_20 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD0RG_1RE0RA_1LA0LE_---1LE_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1LD0LG_1LE0LA_1RA0RE_---1RE_0LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_21 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD1RA_1RF1LE_1LD0LB_0RG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_0RD1LA_1LF1RE_1RD0RB_0LG1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_22 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LC_1RE0LC_1RA0RA_0LF0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RC_1LE0RC_1LA0LA_0RF0LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_23 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LE_0RA1LC_0LC0RA_1RG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RE_0LA1RC_0RC0LA_1LG1LE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1913_24 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LE_1RA0LC_0LC1LC_0RD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RE_1LA0RC_0RC1RC_0LD0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
