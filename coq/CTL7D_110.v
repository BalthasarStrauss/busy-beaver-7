(* CTL7D_110.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 110) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_00 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LG_1RE---_0LF0RA_0LC1LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0RG_1LE---_0RF0LA_0RC1RF_1RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_110_01 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD1LE_0LE1RC_1RA1LD_1RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD1RE_0RE1LC_1LA1RD_1LG1RF_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD1RG_1LE1LA_0LA0LF_1LA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD1LG_1RE1RA_0RA0RF_1RA0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_03 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0LG_1LA0LE_0RC1LF_1RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0RG_1RA0RE_0LC1RF_1LA0RC_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_04 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LC1LD_1RE1LE_1RA0LE_---0RG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RC1RD_1LE1RE_1LA0RE_---0LG_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_05 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD---_1LE1LD_1RA0LB_1RA0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD---_1RE1RD_1LA0RB_1LA0RG_1RF0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_06 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD---_1LE1LD_1RA0LB_1RA0LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD---_1RE1RD_1LA0RB_1LA0RG_1RF0LG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_07 : ~halts (TM_from_str "1RB0RF_1RC0RE_0RD0LG_0LE0LB_1LF---_1RA0LC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0LD0RG_0RE0RB_1RF---_1LA0RC_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_08 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD---_1LE1LD_0RF0LC_1RG1RA_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD---_1RE1RD_0LF0RC_1LG1LA_0LD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_09 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0RA_1LB0LD_0LG0LC_0RB---_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0LA_1RB0RD_0RG0RC_0LB---_0RG1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_10 : ~halts (TM_from_str "1RB0RF_1RC0RE_1RD0LG_1LB0LB_0RA0LF_1LG---_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1LD0RG_1RB0RB_0LA0RF_1RG---_0RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_11 : ~halts (TM_from_str "1RB0RF_1RC0RF_0LD---_1LG1LE_0LG1LF_1RG0RD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_0RD---_1RG1RE_0RG1RF_1LG0LD_1LA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD0LA_1LE---_1LF0LC_1RA0LE_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD0RA_1RE---_1RF0RC_1LA0RE_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_110_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD0RA_1RE0LE_1LD0LF_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD0LA_1LE0RE_1RD0RF_1RC0LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1LA0LE_0RG1LF_1RA0LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD---_1RA0RE_0LG1RF_1LA0RG_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_15 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LA_0LF0LE_1LF0LD_1RA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RA_0RF0RE_1RF0RD_1LA0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_16 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1LF_0LF0LE_1LF0LD_1RA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1RF_0RF0RE_1RF0RD_1LA0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_17 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD1LC_1RE0RA_1LA---_0LF1LG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD1RC_1LE0LA_1RA---_0RF1RG_0RB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_18 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD0RA_---0LE_0LF1LE_1RB1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RD0LA_---0RE_0RF1RE_1LB1RG_0RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_19 : ~halts (TM_from_str "1RB0RF_1RC1LE_0LD1RG_1LE1LD_1RA0LB_1LD0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0RD1LG_1RE1RD_1LA0RB_1RD0LE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_20 : ~halts (TM_from_str "1RB0RF_1RC1LE_0LD1RG_1LE1LD_1RA0LB_1LD0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0RD1LG_1RE1RD_1LA0RB_1RD0LE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_21 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD---_1RF1LE_0RF0LE_0LB1RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD---_1LF1RE_0LF0RE_0RB1LG_1LA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_22 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LC_1LE0LC_0RA0LA_0RG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1RC_1RE0RC_0LA0RA_0LG1LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_23 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1RD_1LA1RE_1LG0LA_0RE0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1LD_1RA1LE_1RG0RA_0LE0RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_110_24 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_1LE0LD_1LB1LG_0RE---_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_1RE0RD_1RB1RG_0LE---_0RF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
