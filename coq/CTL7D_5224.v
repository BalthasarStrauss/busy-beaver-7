(* CTL7D_5224.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5224) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LD_1RE1LC_0RD0LA_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RD_1LE1RC_0LD0RA_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_01 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1LA_0RE0LD_1RF0LA_1RA0RC_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_---1RA_0LE0RD_1LF0RA_1LA0LC_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5224_02 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LF_1RE0LE_1LF0RA_1LA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD0RF_1LE0RE_1RF0LA_1RA0RF_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_03 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD1RE_1LE0RC_---0LF_1LC1LA_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1LD1LE_1RE0LC_---0RF_1RC1RA_1RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_04 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RE0LD_1LE0LC_1RF---_1RB1LA_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0LE0RD_1RE0RC_1LF---_1LB1RA_0LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RE0LD_1LE0LC_1RF---_1RB1LA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0LE0RD_1RE0RC_1LF---_1LB1RA_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5224_06 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LA0LD_1LC0LF_1RD1RA_1LB0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RA0RD_1RC0RF_1LD1LA_1RB0LA_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_07 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LA0RD_---1LB_0RF0LF_1RC0RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RA0LD_---1RB_0LF0RF_1LC0LG_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_08 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RA_0LA0LE_0LF0RF_0LC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0LA_0RA0RE_0RF0LF_0RC0RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_0RA1LE_0LF1LE_1LD1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_0RD1RF_0LA1RE_0RF1RE_1RD1RC_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5224_10 : ~halts (TM_from_str "1RB1LG_1RC1RC_1RD0RA_0RE0RE_1LF0RA_0LA0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1LD0LA_0LE0LE_1RF0LA_0RA0RE_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5224_11 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RD1LC_0RA0LE_1LB1LE_---0LG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LD1RC_0LA0RE_1RB1RE_---0RG_0LB0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5224_12 : ~halts (TM_from_str "1RB1RA_0LC1RD_---1LD_1LE0LF_1RA0RA_1LG1LD_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_---1RD_1RE0RF_1LA0LA_1RG1RD_0RD1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5224_13 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LD1RC_0LE1LB_1RF0RG_1RA---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RD1LC_0RE1RB_1LF0LG_1LA---_1RC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5224_14 : ~halts (TM_from_str "1RB1RA_0RC0RD_0LD0RC_1LE0RA_1LF0LC_0LG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_0RD0LC_1RE0LA_1RF0RC_0RG0RB_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5224_15 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD---_1LE1LD_1LF0LD_1RG1RB_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD---_1RE1RD_1RF0RD_1LG1LB_0RD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_16 : ~halts (TM_from_str "1RB1RA_0RC1LG_0RD1RA_1RE0RD_1LF---_1RF0LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_0LD1LA_1LE0LD_1RF---_1LF0RG_1RB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_17 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LC0LD_0RA0LE_1LF0LA_0RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LB_1RC0RD_0LA0RE_1RF0RA_0LA0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_18 : ~halts (TM_from_str "1RB1RA_1LB1RC_0RA1LD_0LG0RE_1LC0LF_1LE1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1LC_0LA1RD_0RG0LE_1RC0RF_1RE1RC_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD1LD_0RA0LE_0LF0LA_0RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD1RD_0LA0RE_0RF0RA_0LC1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LE0LD_1LC0LA_0RA0LF_0LE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RE0RD_1RC0RA_0LA0RF_0RE0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5224_21 : ~halts (TM_from_str "1RB1RA_1LC1LE_---0LD_1LE0LG_1LA0RF_0RC1RE_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_---0RD_1RE0RG_1RA0LF_0LC1LE_1RD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_22 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RB1LD_0LE0LC_1RA1LF_0RG0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LB1RD_0RE0RC_1LA1RF_0LG0RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5224_23 : ~halts (TM_from_str "1RB1RC_0LA0LC_1RD1LE_1RE0RF_1LC1LA_---0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RC_1LD1RE_1LE0LF_1RC1RA_---0LG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5224_24 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD1RA_1RE0LF_---0LA_1LF1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD1LA_1LE0RF_---0RA_1RF1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
