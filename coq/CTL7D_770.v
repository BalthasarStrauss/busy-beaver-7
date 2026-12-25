(* CTL7D_770.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 770) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_00 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_1RE0RB_1RD0RF_1LB1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_1LE0LB_1LD0LF_1RB1LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_01 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LE0LD_1LE0LC_1RF0RD_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RE0RD_1RE0RC_1LF0LD_1LA0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_02 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LE0LD_1RD1LC_1RA0LF_1LB0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RE0RD_1LD1RC_1LA0RF_1RB0LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_770_03 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LF0RD_1LB1LE_1LD---_1RG1LD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RF0LD_1RB1RE_1RD---_1LG1RD_0LA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_04 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LG0LD_1RE0LE_0RB1LA_0RD---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RG0RD_1LE0RE_0LB1RA_0LD---_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_05 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LG1LD_1LE0LB_0RB0RC_1RE0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RG1RD_1RE0RB_0LB0LC_1LE0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_06 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LG1LD_1LE0LB_0RB1LE_1RE0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RG1RD_1RE0RB_0LB1RE_1LE0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_770_07 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RA1LD_1RE1LB_1RB0RF_0LD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LA1RD_1LE1RB_1LB0LF_0RD1LE_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_770_08 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LA_0RA0RD_0LC0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RA_0LA0LD_0RC0LF_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_770_09 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LA_0RA0RD_0LC1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RA_0LA0LD_0RC1LE_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LC0LC_1RF0RC_1LD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RC0RC_1LF0LC_1RD0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_770_11 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE1LD_1RE1LB_---0RF_0LD1RA_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE1RD_1LE1RB_---0LF_0RD1LA_1RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_770_12 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RG1RD_---0LE_0LF1LE_1RC1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LG1LD_---0RE_0RF1RE_1LC1RF_1LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_13 : ~halts (TM_from_str "1RB0RG_1LC0LG_---1LD_0LE1LD_1RF0LB_1RF1RA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_---1RD_0RE1RD_1LF0RB_1LF1LA_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_14 : ~halts (TM_from_str "1RB0RG_1LC0LG_---1RD_0LE1LD_1RF0LB_1LF1RA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_---1LD_0RE1RD_1LF0RB_1RF1LA_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_15 : ~halts (TM_from_str "1RB0RG_1LC0LG_---1RD_0LE1LD_1RF0LB_1RF1RA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_---1LD_0RE1RD_1LF0RB_1LF1LA_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_16 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RE0RD_1LE0LB_0RA1LF_1LD---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_0LE0LD_1RE0RB_0LA1RF_1RD---_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_770_17 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RE1LD_1RC1LB_0LA0RF_1RG1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_0LE1RD_1LC1RB_0RA0LF_1LG1LE_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_18 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RD0LB_1RE0RC_1RF---_1RA1LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_1LD0RB_1LE0LC_1LF---_1LA1RD_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_19 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LC0LD_1RE1RC_0RF0LA_0LB1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RC0RD_1LE1LC_0LF0RA_0RB1LA_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LB_1LE0LC_1RF0LB_1RD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1RB_1RE0RC_1LF0RB_1LD0LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LB_1LE0LF_1RF0LB_0LD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1RB_1RE0RF_1LF0RB_0RD0LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1RC_1LF0RE_1LD---_0LG1LB_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1LC_1RF0LE_1RD---_0RG1RB_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_23 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LE1LD_0LB---_1LF1LE_1LG1RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RE1RD_0RB---_1RF1RE_1RG1LG_1LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_770_24 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF0LD_0LE0LC_1RA0LF_1LE0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF0RD_0RE0RC_1LA0RF_1RE0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
