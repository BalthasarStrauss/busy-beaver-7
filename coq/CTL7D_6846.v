(* CTL7D_6846.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6846) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6846_00 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LA1LC_1RF1RE_0RF---_0LG0RA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_1RA1RC_1LF1LE_0LF---_0RG0LA_0RC0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6846_01 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RF1RD_0LB1LA_1LD1RF_1RA1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_0LF1LD_0RB1RA_1RD1LF_1LA1LE_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_02 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_03 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_1RF0LB_1LG1RF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_1LF0RB_1RG1LF_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_04 : ~halts (TM_from_str "1RB0RG_0LC1RE_0LD1LC_0RA0RB_1RF0RD_1RB0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_0RD1RC_0LA0LB_1LF0LD_1LB0RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_05 : ~halts (TM_from_str "1RB0RG_0LC1RE_0LD1LC_0RA0RB_1RF0RD_1RB0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_0RD1RC_0LA0LB_1LF0LD_1LB0RE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6846_06 : ~halts (TM_from_str "1RB0RG_0LC1RF_0LD1LC_1RE0RE_1LB1RA_---0RE_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_0RD1RC_1LE0LE_1RB1LA_---0LE_1LE1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_07 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RG_1LD1LE_1RF0LC_0RC0RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LG_1RD1RE_1LF0RC_0LC0LA_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6846_08 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RC_1LB0LE_---1RF_0LA1RF_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1LC_1RB0RE_---1LF_0RA1LF_1LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6846_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RF_0LE0LC_0LF1RC_1LA1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LF_0RE0RC_0RF1LC_1RA1RE_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_10 : ~halts (TM_from_str "1RB0RG_0RC0RD_1RD---_0LE1RA_0LB1LF_1LE0RE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1LD---_0RE1LA_0RB1RF_1RE0LE_1RB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_11 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD---_1LE1LD_1LF1RE_1LA0LD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD---_1RE1RD_1RF1LE_1RA0RD_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_12 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD1RA_1RB0RE_0LC1LF_0RB0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD1LA_1LB0LE_0RC1RF_0LB0RB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_13 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0RD_0LB0LE_1LD1RF_0RA0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0LD_0RB0RE_1RD1LF_0LA0RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_14 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0RD_0LB0LE_1LD1RF_0RA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0LD_0RB0RE_1RD1LF_0LA0RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_15 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LB0LF_1LD1RE_---1LA_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RB0RF_1RD1LE_---1RA_0LA1LD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_16 : ~halts (TM_from_str "1RB0RG_1LC1LC_1LD0LB_0RE1LB_0RF1RE_0RA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1RD0RB_0LE1RB_0LF1LE_0LA1LF_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LE0RD_---0RE_1LF0LE_1RA0LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_0RE0LD_---0LE_1RF0RE_1LA0RG_0LB0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_18 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RE0LD_0LC1LD_1RF1LA_0RB0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1LE0RD_0RC1RD_1LF1RA_0LB0LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_19 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LA0RB_1LE0LF_---0LB_1LD1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RA0LB_1RE0RF_---0RB_1RD1LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_20 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RE1LA_1LD0RB_0LE1LF_0LA0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0LE1RA_1RD0LB_0RE1RF_0RA0RF_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6846_21 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1LA0LB_0RF0LD_1RD0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RB_1RA0RB_0LF0RD_1LD0LA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_22 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LF1LD_1RB0LC_1RA1RC_---0LE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RF1RD_1LB0RC_1LA1LC_---0RE_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_23 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE0RD_1LF1LC_1LF0LD_0RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE0LD_1RF1RC_1RF0RD_0LG0LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6846_24 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RE_1LB0LB_1LF0RA_1LF1LC_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LE_1RB0RB_1RF0LA_1RF1RC_0LF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
