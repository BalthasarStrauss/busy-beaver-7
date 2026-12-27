(* CTL7D_5407.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5407) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_00 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1RG_1LE1LD_1LE0LF_1RB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1LG_1RE1RD_1RE0RF_1LB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_01 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LE1LE_1LF1LE_1RB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RE1RE_1RF1RE_1LB0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5407_02 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA1RF_0RD1RB_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD1LE_0RA1LF_0LD1LB_0LB0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5407_03 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA1RF_1LC0RD_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD1LE_0RA1LF_1RC0LD_0LB0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5407_04 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD1LA_1LD1LA_1RA1RF_1RC0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0RD1RA_1RD1RA_1LA1LF_1LC0LG_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5407_05 : ~halts (TM_from_str "1RB0LB_0RC1RA_0RD1LD_1LE0LG_1LF1RB_1LG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LA_0LD1RD_1RE0RG_1RF1LB_1RG---_0LB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5407_06 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RA_1RE1LE_0RG0RF_1RC0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD1LA_1LE1RE_0LG0LF_1LC0LD_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_07 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LB0RD_1RC1RE_0RC1RF_0RG---_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RB0LD_1LC1LE_0LC1LF_0LG---_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_08 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_1RE1RD_0RF0RG_1LB1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_1LE1LD_0LF0LG_1RB1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_09 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_1RE1RD_0RF0RG_1LE1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_1LE1LD_0LF0LG_1RE1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_10 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LF_1RE1RB_1LE1LA_0RB1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RF_1LE1LB_1RE1RA_0LB1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_11 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RF_1RE1RB_0LF1LA_0RB1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LF_1LE1LB_0RF1RA_0LB1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_12 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1RE1RB_1LE1LF_1RB0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1LE1LB_1RE1RF_1LB0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_13 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1RB_0LF0LA_0RC1RE_1RF1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD1LB_0RF0RA_0LC1LE_1LF1RG_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_14 : ~halts (TM_from_str "1RB0LC_0RC1RD_1RD0LG_1RE0LE_0LF0RA_1LC1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1LD0RG_1LE0RE_0RF0LA_1RC1RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5407_15 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_1RA---_0RF1RC_1LF1LG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RB_1LA---_0LF1LC_1RF1RG_1LG0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_16 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LG_1LE0RF_1LA1RD_1RB1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RG_1RE0LF_1RA1LD_1LB1LE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_17 : ~halts (TM_from_str "1RB0LC_1LA1RB_1RD1LG_1RE1LF_---0RF_0LA1RB_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_1LD1RG_1LE1RF_---0LF_0RA1LB_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_18 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RE1RA_1RF0RA_0RG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LE1LA_1LF0LA_0LG0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_19 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RF1RE_1RB---_1RG0RA_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LF1LE_1LB---_1LG0LA_0RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5407_20 : ~halts (TM_from_str "1RB0LC_1RC0LF_0LD0RB_0RE1RE_1LA---_0RA0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_0RD0LB_0LE1LE_1RA---_0LA0RG_1LA1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5407_21 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_0LE1RB_1RD0RB_1LG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1RA0LD_0RE1LB_1LD0LB_1RG1RE_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_22 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_1LE0LA_1LF1LD_0RB---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_1RE0RA_1RF1RD_0LB---_1LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5407_23 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_1LA1RC_1LF0LD_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LE0LD_1RA1LC_1RF0RD_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5407_24 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA1LB_1RD0LB_0RF1LD_1RG1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0LA1RB_1LD0RB_0LF1RD_1LG1LC_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
