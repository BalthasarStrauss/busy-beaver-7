(* CTL7D_5199.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5199) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_00 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0LD_1RE1RG_1LA1RB_1RA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD0RD_1LE1LG_1RA1LB_1LA0RA_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5199_01 : ~halts (TM_from_str "1RB0LG_0LC0RG_0RE0LD_1LC1RB_1LD0LF_1LA---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LG_0LE0RD_1RC1LB_1RD0RF_1RA---_1RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_02 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1RE1RA_1LC0LE_1RD1LG_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1LE1LA_1RC0RE_1LD1RG_1RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_03 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1RE1RA_1LC0LE_1RD1LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1LE1LA_1RC0RE_1LD1RG_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_1LE0LE_0LA0LD_0RA---_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LF_1RE0RE_0RA0RD_0LA---_1LF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1RG_0LE1LD_0RA0LF_1LD---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1LG_0RE1RD_0LA0RF_1RD---_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_06 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LC1RB_1LA1LE_1LF0LB_0LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RC1LB_1RA1RE_1RF0RB_0RD0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_07 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1LG_0RE---_1RF0RF_1LG1RE_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD1RG_0LE---_1LF0LF_1RG1LE_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0LA_0LD1LA_1RF---_1LA1RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0RA_0RD1RA_1LF---_1RA1LA_1LD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5199_09 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RE_1LE0LF_1RB1RC_0LB---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LE_1RE0RF_1LB1LC_0RB---_0RE0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5199_10 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD1LC_1LE0RA_1LF0LE_0LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD1RC_1RE0LA_1RF0RE_0RA0RC_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_11 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LD1RC_1LE1RG_---1LF_0LA0LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_0RD1LC_1RE1LG_---1RF_0RA0RB_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0LD_0RB1LE_1LF0LC_1RB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0RD_0LB1RE_1RF0RC_1LB1LF_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LC_0LF1LA_0RA1LD_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RC_0RF1RA_0LA1RD_1RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RB0LD_1RE0RG_1RB1LA_0LE0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LB0RD_1LE0LG_1LB1RA_0RE0LC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_15 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LF0LD_1RE1LC_0RB0RB_---0LA_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RF0RD_1LE1RC_0LB0LB_---0RA_1LE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_16 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LE0LD_1LC1LF_0RD0LC_0RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RE0RD_1RC1RF_0LD0RC_0LA1LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5199_17 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0LD_0LF0RE_0RA1LC_1LA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0RD_0RF0LE_0LA1RC_1RA0RC_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_18 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0LA0LE_0LF1LD_1RB0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_0RA0RE_0RF1RD_1LB0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0LA0LE_0LF1LD_1RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_0RA0RE_0RF1RD_1LB0RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_20 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1LD_1LE1RF_---1LC_0LA0RA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD1RD_1RE1LF_---1RC_0RA0LA_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_21 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RF_1LE0LD_1LA0LB_0RA1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LF_1RE0RD_1RA0RB_0LA1LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_22 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1LG_---1LE_1RA0LF_0LE1RC_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1RG_---1RE_1LA0RF_0RE1LC_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_23 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0LF0LE_0LF1LD_1RB0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LA_0RF0RE_0RF1RD_1LB0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5199_24 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_0LA0LE_0LF1LD_1RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_0RA0RE_0RF1RD_1LB0RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
