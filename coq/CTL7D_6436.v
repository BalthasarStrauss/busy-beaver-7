(* CTL7D_6436.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6436) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6436_00 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RF_1LA0LE_0RB0LD_0RC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RA1LF_1RA0RE_0LB0RD_0LC0RB_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6436_01 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RB_1LC1RC_0LG1LF_1LC---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LB_1RC1LC_0RG1RF_1RC---_0RD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_02 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_03 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0LB_1LA1RF_0RF0LC_0RG0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0RB_1RA1LF_0LF0RC_0LG0LC_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_04 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1LG_0LD1RA_0RF0RB_0RC1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1RG_0RD1LA_0LF0LB_0LC1RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_05 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RA1LA_0RE0RD_0RC1LG_0LF1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1LA1RA_0LE0LD_0LC1RG_0RF1LE_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_06 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1LA1LG_1RD0RB_0LD1LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD---_1RA1RG_1LD0LB_0RD1RE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RC_---1LE_0LF1LA_0LG1RB_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LC_---1RE_0RF1RA_0RG1LB_1LC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_08 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RE_1RE0LD_0LA0RG_0RF0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD0LE_1LE0RD_0RA0LG_0LF0LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_09 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RG_0LE---_0LD1RA_0RB1LB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LG_0RE---_0RD1LA_0LB1RB_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_10 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD0RD_0LD1RE_1RF---_0RB1LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD0LD_0RD1LE_1LF---_0LB1RC_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_11 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1LA0RA_0RF0RA_1LB---_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_1RA0LA_0LF0LA_1RB---_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_12 : ~halts (TM_from_str "1RB1LG_1RC1LG_1LD0RB_---1LE_1RF0RF_0LD0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RG_1RD0LB_---1RE_1LF0LF_0RD0RA_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_13 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD0LA_1LE1RD_0LC0RF_1LA0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD0RA_1RE1LD_0RC0LF_1RA0LF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6436_14 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0LF_---0LG_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0RF_---0RG_0LE1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_15 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0RD1LE_1LB0LC_---0RG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0LA0RD_0LD1RE_1RB0RC_---0LG_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_16 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RF0LD_1LE---_1LA0LF_1LG0RC_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LF0RD_1RE---_1RA0RF_1RG0LC_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_17 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_0RE---_1LF0LA_1LG0LA_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_0LE---_1RF0RA_1RG0RA_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_18 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RD_0RE0LD_0LC0RF_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LD_0LE0RD_0RC0LF_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6436_19 : ~halts (TM_from_str "1RB1RB_1RC1LD_1LA0RE_1LG0LE_0LE1RF_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RD_1RA0LE_1RG0RE_0RE1LF_1LG---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6436_20 : ~halts (TM_from_str "1RB1RC_0LB1LA_0RD0RC_0RE0RG_1RF1LA_1LF1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB1RA_0LD0LC_0LE0LG_1LF1RA_1RF1RB_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6436_21 : ~halts (TM_from_str "1RB1RC_0LC---_1RE0LD_0RC0LC_0RF1RA_1LG1RF_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LE0RD_0LC0RC_0LF1LA_1RG1LF_1RC0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_22 : ~halts (TM_from_str "1RB1RC_0RC1LC_1LD0RA_1LE1LG_1RC1LF_0LE---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RC_1RD0LA_1RE1RG_1LC1RF_0RE---_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_23 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LD0RC_1LE1LB_0LD1LF_0RA1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RD0LC_1RE1RB_0RD1RF_0LA1LF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6436_24 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0LB_1LE0RG_0RF---_0LD0RA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD0RB_1RE0LG_0LF---_0RD0LA_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
