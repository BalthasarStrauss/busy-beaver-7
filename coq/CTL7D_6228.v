(* CTL7D_6228.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6228) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB0LG_1LE1RD_0RB1LF_0LA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB0RG_1RE1LD_0LB1RF_0RA0RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6228_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD1RC_0LE0LD_1RF1LD_0RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD1LC_0RE0RD_1LF1RD_0LA0LG_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_02 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_1RA0LE_1LA1LF_0LG---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_1LA0RE_1RA1RF_0RG---_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_03 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RB_0RB0LE_1LA1LF_0LC---_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LB_0LB0RE_1RA1RF_0RC---_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_04 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LF1LA_0LE0RB_0LG0RB_0RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RF1RA_0RE0LB_0RG0LB_0LC---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_05 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_1LB0LE_1LC1LG_---1RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_1RB0RE_1RC1RG_---1LA_0LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_06 : ~halts (TM_from_str "1RB1LE_0LC1LF_---0RD_1RE1RB_1LB0RG_0LA0LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---0LD_1LE1LB_1RB0LG_0RA0RF_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_07 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RF_1RE---_1LB0LC_1LG1RF_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LF_1LE---_1RB0RC_1RG1LF_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_08 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD0RC_1LA---_1LF1LB_0LG0LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD0LC_1RA---_1RF1RB_0RG0RA_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6228_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD---_1RE0RF_1LA0LE_1RG0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD---_1LE0LF_1RA0RE_1LG0RB_0LA1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_10 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LC0RB_0LD1RA_0RF0RE_1RG0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RC0LB_0RD1LA_0LF0LE_1LG0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_11 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD---_0LD1RA_1LE0LD_0RG0RF_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD---_0RD1LA_1RE0RD_0LG0LF_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6228_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1LD1RE_---1RA_1RC0LA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD0LB_1RD1LE_---1LA_1LC0RA_1RG0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6228_13 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD1LG_0LD1RE_1RF---_0RB0RF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD1RG_0RD1LE_1LF---_0LB0LF_1LG0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_14 : ~halts (TM_from_str "1RB1LF_1LC0RC_---1LD_0RE0LG_1RF0RA_0LD1RE_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_---1RD_0LE0RG_1LF0LA_0RD1LE_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_15 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RA0LD_1LA1LE_0LF---_1LC0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LA0RD_1RA1RE_0RF---_1RC0LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_16 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RA0LD_0LE---_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LA0RD_0RE---_0LE1LF_1RG1LB_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_17 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LC0LD_1RE---_1LA1RB_1LE0LE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0RC0RD_1LE---_1RA1LB_1RE0RE_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_18 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD0RC_1RE0LF_1LA0RG_0LB---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD0LC_1LE0RF_1RA0LG_0RB---_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6228_19 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD1LB_0RE0LF_1RC1RE_0LA0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB0LC_1RD1RB_0LE0RF_1LC1LE_0RA0RD_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_20 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD0LE_1LC1RD_1LA0LF_1RC1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_0LD0RE_1RC1LD_1RA0RF_1LC1RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_21 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LB_0RA1LE_0LF---_0LA0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RB_0LA1RE_0RF---_0RA0RC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_---0LD_1LE1LE_1LF0LC_1LA0RF_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_---0RD_1RE1RE_1RF0RC_1RA0LF_0RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6228_23 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD---_0RE0RB_1RF1LC_1LF0RA_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD---_0LE0LB_1LF1RC_1RF0LA_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6228_24 : ~halts (TM_from_str "1RB1RA_0LC1LE_1LA1LD_1LC0LC_1LG1RF_---0RE_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RE_1RA1RD_1RC0RC_1RG1LF_---0LE_1RG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
