(* CTL7D_5351.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5351) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_00 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RF_1LE1LD_0LA0LC_0RB1LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LF_1RE1RD_0RA0RC_0LB1RG_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5351_01 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LC_1RF1LE_1RE0LF_0LC0RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RC_1LF1RE_1LE0RF_0RC0LA_1RD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5351_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LC_1RF1LE_1RE0LF_0LC0RA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RC_1LF1RE_1LE0RF_0RC0LA_1LC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5351_03 : ~halts (TM_from_str "1RB0LA_1RC0RA_0LD1RF_0RB1LE_0LD1LC_---1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0RD1LF_0LB1RE_0RD1RC_---1LG_1LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_04 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RA_0RE0RC_1RF---_1LG1LF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LA_0LE0LC_1LF---_1RG1RF_0RA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5351_05 : ~halts (TM_from_str "1RB0LA_1RC1RB_0RD0RC_1LE1LF_0LD1LD_1LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_0LD0LC_1RE1RF_0RD1RD_1RG1RA_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5351_06 : ~halts (TM_from_str "1RB0LB_0LC0RF_0LF0RD_1RE1RG_1RC1RB_1RF1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0RF0LD_1LE1LG_1LC1LB_1LF1RC_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5351_07 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD0RE_0LA1RF_1LA1LA_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD0LE_0RA1LF_1RA1RA_0LB0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5351_08 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA1RF_0RD0LC_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD1LE_0RA1LF_0LD0RC_0LB0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5351_09 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA1RF_0RD0RD_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD1LE_0RA1LF_0LD0LD_0LB0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5351_10 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD1LG_1LD1LA_1RA1RF_1RC1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0RD1RG_1RD1RA_1LA1LF_1LC1LB_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_11 : ~halts (TM_from_str "1RB0LB_0RC1RB_0RD1RG_1LE1LD_0RD0LF_1RB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_0LD1LG_1RE1RD_0LD0RF_1LB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5351_12 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD1RE_0LA1LC_1RF0RG_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD1LE_0RA1RC_1LF0LG_---0LG_1LC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_13 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LA1LE_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RA1RE_1RF1RE_0LG0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_14 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LD1LE_1LF1LE_0RB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RD1RE_1RF1RE_0LB0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_15 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LB0RD_1RC1RE_0RC0RF_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RB0LD_1LC1LE_0LC0LF_1LG---_0LA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5351_16 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LC1LA_1RA1RE_1RF0RG_0LG1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RC1RA_1LA1LE_1LF0LG_0RG1RA_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_17 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_1RE1RD_0RF0RG_1LB0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_1LE1LD_0LF0LG_1RB0LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5351_18 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RD1LB_1RB1LE_1RF1RC_---1RA_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0LD1RB_1LB1RE_1LF1LC_---1LA_0LE1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_19 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RF_1RE1RB_1LE1LA_0LG---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LF_1LE1LB_1RE1RA_0RG---_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_20 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1RE1RB_0LF1LA_1LE1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1LE1LB_0RF1RA_1RE1LF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_21 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1RE1RF_1LE1LA_1RC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1LE1LF_1RE1RA_1LC0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_22 : ~halts (TM_from_str "1RB0LB_1RC1LG_0RD0RF_1RE---_1LE0LA_0RE0RE_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_0LD0LF_1LE---_1RE0RA_0LE0LE_1LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5351_23 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0RC_0LE1LG_0RF0LF_1RB0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0LC_0RE1RG_0LF0RF_1LB0LE_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5351_24 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LF1LA_0RE1RF_1LB1RG_0RD1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1RF1RA_0LE1LF_1RB1LG_0LD1LA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
