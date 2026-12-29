(* CTL7D_6491.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6491) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_00 : ~halts (TM_from_str "1RB0RC_1LC0RC_1LE1RD_1RF0RB_1LF0LC_0RG1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1RE1LD_1LF0LB_1RF0RC_0LG1RB_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_01 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RD1LD_1LE1RE_1RF0LC_1LG0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LD1RD_1RE1LE_1LF0RC_1RG0LG_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_02 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1LG_0LE0LC_1LA0LF_0RB1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD1RG_0RE0RC_1RA0RF_0LB1LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6491_03 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RD1LB_1RE1RA_---0RF_0LA1RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1LD1RB_1LE1LA_---0LF_0RA1LG_1LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_04 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RA1LD_1RE0LB_1RF1LE_0LD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1LA1RD_1LE0RB_1LF1RE_0RD0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_05 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC0LC_0LB1LF_0LG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_0LC0RC_0RB1RF_0RG0LA_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RC0LD_0RE1LF_1LA---_0RB0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LC0RD_0LE1RF_1RA---_0LB0RG_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_07 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RE0LD_1LC1LF_---0RA_1RF0LG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1LE0RD_1RC1RF_---0LA_1LF0RG_1LC1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6491_08 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_1LA0LB_0RF0RA_1RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RB_1RA0RB_0LF0LA_1LD1LG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6491_09 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0LG_1RC0LE_1LC1LF_0LD---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD0RG_1LC0RE_1RC1RF_0RD---_1RA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6491_10 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0RF_0RE0LE_1LD1LA_1LG0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0LF_0LE0RE_1RD1RA_1RG0LG_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6491_11 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LE0LD_1LC0RA_1RA1LF_0LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RD_1RE0RD_1RC0LA_1LA1RF_0RG---_1RA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_12 : ~halts (TM_from_str "1RB0RE_0LC1RE_0LE1LD_1LE0LG_0RF0LD_1RA1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_0RE1RD_1RE0RG_0LF0RD_1LA1LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_13 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RA1LD_1RD0RF_1LD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LA1RD_1LD0LF_1RD0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6491_14 : ~halts (TM_from_str "1RB0RE_1LC1RD_---0LD_1RA1LD_0RF0LB_0RA0RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_---0RD_1LA1RD_0LF0RB_0LA0LG_0RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_15 : ~halts (TM_from_str "1RB0RE_1RC1LF_0LD0RA_0LE1LE_1LB1LC_0RA0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0RD0LA_0RE1RE_1RB1RC_0LA0RG_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_16 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LA_0LA1LD_1RB1RA_---0LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RA_0RA1RD_1LB1LA_---0RG_0RE0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_17 : ~halts (TM_from_str "1RB0RF_0LC1LB_1LE1LD_0LC1RG_0RA0LD_1RD---_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1RE1RD_0RC1LG_0LA0RD_1LD---_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6491_18 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6491_19 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_1RB1LB_1LF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_1LB1RB_1RF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_20 : ~halts (TM_from_str "1RB0RF_0RC1LB_1LD1RA_0LE0LG_1LA1LF_1RC1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RB_1RD1LA_0RE0RG_1RA1RF_1LC1LD_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_21 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RB0LD_1RE1LC_1RA1LC_1RG---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LB0RD_1LE1RC_1LA1RC_1LG---_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_22 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0RB_1LE1RG_0LB0LD_1RD---_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0LB_1RE1LG_0RB0RD_1LD---_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_23 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LF0RD_1RE0LE_1LD0LA_1RG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0RF0LD_1LE0RE_1RD0RA_1LG1LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6491_24 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD1LB_0RA1RD_0LC1LB_1LA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LD1RB_0LA1LD_0RC1RB_1RA0LG_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
