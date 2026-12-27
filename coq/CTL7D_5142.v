(* CTL7D_5142.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5142) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_00 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_1RC1LE_0LD1RA_1LG0RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE1RD_1LC1RE_0RD1LA_1RG0LG_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_01 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_0LC1LD_0RF0RA_1LC0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LE0RD_0RC1RD_0LF0LA_1RC0LG_1LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_02 : ~halts (TM_from_str "1RB1RF_1LC0LA_0RA0LD_1LE1LG_1LC0RC_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0LA0RD_1RE1RG_1RC0LC_0LD1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5142_03 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LE1LD_0LB1LB_0RA1RE_---1RG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RE1RD_0RB1RB_0LA1LE_---1LG_0LE1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_04 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE0LD_0RE1LB_1RA0LA_1RG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE0RD_0LE1RB_1LA0RA_1LG---_1LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_05 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LD0LB_1RA0LF_1LB0RD_1LA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0RD0RB_1LA0RF_1RB0LD_1RA0RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5142_06 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF0LD_0LE1LB_1RA1LC_0RE0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF0RD_0RE1RB_1LA1RC_0LE0LC_---0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_1RG1LE_1LB0LE_1LF0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_1LG1RE_1RB0RE_1RF0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE1LD_0RE0LA_1RA0LF_0LC---_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE1RD_0LE0RA_1LA0RF_0RC---_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5142_09 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD1LA_1RE1LG_0RA1RE_---0RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD1RA_1LE1RG_0LA1LE_---0LG_1RD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5142_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RA0LD_1LE0LA_0RE0LB_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LA0RD_1RE0RA_0LE0RB_0LC1RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5142_11 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LE0LD_0LB---_1RD1LF_1LB0RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RE0RD_0RB---_1LD1RF_1RB0LG_0LA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_12 : ~halts (TM_from_str "1RB1RF_1LC1RG_---0RD_0LF1LE_1LD1RC_0RA0LD_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_---0LD_0RF1RE_1RD1LC_0LA0RD_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_13 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RA0LD_0LE1RC_1LF0LB_0RD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LA0RD_0RE1LC_1RF0RB_0LD0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_14 : ~halts (TM_from_str "1RB1RF_1RC0RB_0RD0RC_1LE0LF_1LA---_1LG0LC_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_0LD0LC_1RE0RF_1RA---_1RG0RC_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_15 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD1LB_0LE0LC_1RE0RA_1RG1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD1RB_0RE0RC_1LE0LA_1LG1LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5142_16 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1LC_1LE0LC_1RB0RA_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1RC_1RE0RC_1LB0LA_0LG0LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_17 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD---_0LE1LG_0RA1LA_1RG0LD_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD---_0RE1RG_0LA1RA_1LG0RD_1RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5142_18 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LF_1RE0LC_1LC0RG_1RA0LD_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RF_1LE0RC_1RC0LG_1LA0RD_0RF0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5142_19 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0RA_1LE0RE_0LF0LE_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0LA_1RE0LE_0RF0RE_1LG0RC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5142_20 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1LC_0RE0RA_1RA1LF_1LA---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD1RC_0LE0LA_1LA1RF_1RA---_0RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_21 : ~halts (TM_from_str "1RB1RG_1LB1LC_1LD1LC_1LE0LC_1RF0LF_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1RD1RC_1RE0RC_1LF0RF_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_22 : ~halts (TM_from_str "1RB1RG_1LB1RC_1LD1LC_1LE0LC_1RF0RA_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_1RD1RC_1RE0RC_1LF0LA_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_23 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RD1LA_1LD1LE_1RF0RA_---0LA_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LD1RA_1RD1RE_1LF0LA_---0RA_0LD0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5142_24 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RF0LD_1LE1LE_1LB---_0LA0RA_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LF0RD_1RE1RE_1RB---_0RA0LA_0LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
