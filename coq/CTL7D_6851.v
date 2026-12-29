(* CTL7D_6851.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6851) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RF_0LA1LG_1RB0LB_0RG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LF_0RA1RG_1LB0RB_0LG1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_1LB1LG_0LF1RE_---0RG_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LA0RD_1RB1RG_0RF1LE_---0LG_0LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6851_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LE1LA_0RG0RB_0LF---_0LA1RG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RE1RA_0LG0LB_0RF---_0RA1LG_0RB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6851_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LG1LA_---0RE_0RF0LA_1RA0RG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RG1RA_---0LE_0LF0RA_1LA0LG_1RF0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_04 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LD1LB_1RA0LB_0RG0RF_0RA1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0RD1RB_1LA0RB_0LG0LF_0LA1LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_05 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RE1RD_1LF0RC_0LF1LG_1LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1LE1LD_1RF0LC_0RF1RG_1RA1RF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_06 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0RD_0LA0RE_1LD1RF_1RA0RG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0RD0LD_0RA0LE_1RD1LF_1LA0LG_0RB0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_07 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD0LA_0LD1LB_1RF---_1LD1RG_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD0RA_0RD1RB_1LF---_1RD1LG_0LG0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_08 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RF_1RE1LE_0LA0RB_1RA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD1LF_1LE1RE_0RA0LB_1LA1LG_1RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6851_09 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RA_1LB0RA_1RA0LF_1LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD1LA_1RB0LA_1LA0RF_1RG0RD_---0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_1LA---_0LF1LE_1LA0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0LG_1RA---_0RF1RE_1RA0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1LD_---1LF_1LF1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LE_1RA1RD_---1RF_1RF1LG_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6851_12 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1LA0LA_0RD0RF_0RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LG_1RA0RA_0LD0LF_0LA0RD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RE_1RG1LC_0RB0LF_1LC0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LE_1LG1RC_0LB0RF_1RC0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_14 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RD_1LG0RE_0LA0RF_1RG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LD_1RG0LE_0RA0LF_1LG0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_15 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LB1LF_0RE---_0RF0LG_1LC0RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0RB1RF_0LE---_0LF0RG_1RC0LA_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6851_16 : ~halts (TM_from_str "1RB1LF_0LC0RF_---0RD_1LE0RB_1LA0RG_1LG1RE_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_---0LD_1RE0LB_1RA0LG_1RG1LE_0RA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_17 : ~halts (TM_from_str "1RB1LF_0LC1LF_0RE0RD_1RC0RG_1LF---_1LA0LA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RF_0LE0LD_1LC0LG_1RF---_1RA0RA_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_18 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1LD_1LE0RB_0RD0LA_1LA---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1RD_1RE0LB_0LD0RA_1RA---_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_19 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD0RE_1LE0RA_1LF1RF_1RG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_0LD0LE_1RE0LA_1RF1LF_1LG0RA_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_20 : ~halts (TM_from_str "1RB1LF_0RC1LF_0LD0RD_1LE0LF_0RG0RB_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0RD0LD_1RE0RF_0LG0LB_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_21 : ~halts (TM_from_str "1RB1LF_0RC1LF_0LD0RD_1LE0LF_1RB0RA_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0RD0LD_1RE0RF_1LB0LA_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6851_22 : ~halts (TM_from_str "1RB1LF_0RC1LF_1RD0RG_0RE0RC_1LF---_1LA0LB_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_1LD0LG_0LE0LC_1RF---_1RA0RB_0LF1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_23 : ~halts (TM_from_str "1RB1LF_0RC1LG_0LD0RD_1LE0LF_0RG0RA_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0RD0LD_1RE0RF_0LG0LA_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6851_24 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RE_1LE0RG_---0LA_0LG1LA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0LE_1RE0LG_---0RA_0RG1RA_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
