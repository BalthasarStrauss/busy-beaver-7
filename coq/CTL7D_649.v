(* CTL7D_649.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 649) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RF1LD_1RA0LF_0RG1RF_1RD0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LF1RD_1LA0RF_0LG1LF_1LD0RD_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RF1LD_1RA0LF_1LC1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LF1RD_1LA0RF_1RC1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_649_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0RG_0LF0LB_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RC_1LA0LG_0RF0RB_0RF1LG_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LC_1RB1LD_---1LF_0LG0RE_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RC_1LB1RD_---1RF_0RG0LE_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LC1LD_1RA0LF_0RB1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RC1RD_1LA0RF_0LB1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LA0LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LA0LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LD_1RA0LC_0LF0RG_0RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RD_1LA0RC_0RF0LG_0LD1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LF_0RG1RB_0LC1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RF_0LG1LB_0RC1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_649_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA1LF_0RG0LF_1RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA1RF_0LG0RF_1LA0RE_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_649_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA1LF_0RG0LF_1RA0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA1RF_0LG0RF_1LA0RE_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LE0LD_1LC1LE_1RF0RG_1LC0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RE0RD_1RC1RE_1LF0LG_1RC0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LE0LD_1LC1LE_1RF0RG_1LE0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RE0RD_1RC1RE_1LF0LG_1RE0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LF1LD_1RA0LF_0LC1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RF1RD_1LA0RF_0RC1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_649_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_0LB1LB_1RF0LB_1RG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA0RD_0RB1RB_1LF0RB_1LG---_0LC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_649_15 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1LC0LD_1RB0RF_0RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA0RD_1RC0RD_1LB0LF_0LA1LG_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_16 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1LD_1RA0LF_0RG1RF_1RC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA1RD_1LA0RF_0LG1LF_1LC0RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_649_17 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RC1LB_1RA0RA_1LG0LF_1LE---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LC1RB_1LA0LA_1RG0RF_1RE---_1LD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_18 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RE0LD_1LC1RF_1RA0RA_0LC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LE0RD_1RC1LF_1LA0LA_0RC1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_649_19 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD0LC_1LE1LC_1RF0LE_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RD0RC_1RE1RC_1LF0RE_1LA1LG_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_649_20 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD1LC_1RA0LC_0RG1RF_0RA1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RD1RC_1LA0RC_0LG1LF_0LA1LD_1RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_21 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD1LC_1RA0LD_---1RF_1RG1RF_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RD1RC_1LA0RD_---1LF_1LG1LF_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_22 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD1LC_1RA0LD_1RF1RE_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RD1RC_1LA0RD_1LF1LE_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_649_23 : ~halts (TM_from_str "1RB0RE_1LC0RE_0RE0LD_0LC0LF_1RA0RG_1LD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0LE0RD_0RC0RF_1LA0LG_1RD0LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_649_24 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LE1LD_0LC0LA_1RF0RD_---0RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_1RE1RD_0RC0RA_1LF0LD_---0LG_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
