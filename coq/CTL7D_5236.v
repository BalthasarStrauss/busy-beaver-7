(* CTL7D_5236.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5236) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5236_00 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RA0LD_1LE0RF_0LC0LA_1RD1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1LA0RD_1RE0LF_0RC0RA_1LD1LB_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_01 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA0LB_1LE0RE_0RE0RF_1LB1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA0RB_1RE0LE_0LE0LF_1RB1LB_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LC0LD_1LA1LF_0RE0RB_1LD---_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RC0RD_1RA1RF_0LE0LB_1RD---_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_03 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1LD_1LE0RE_1LF0LB_0LA1LF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1RD_1RE0LE_1RF0RB_0RA1RF_1RC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_04 : ~halts (TM_from_str "1RB0LG_1RC0LD_0LB1RE_---1LE_1LF0RE_1LB0LA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_0RB1LE_---1RE_1RF0LE_1RB0RA_0RC0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_05 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0LA0LE_0LG1LD_1RB---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_0RA0RE_0RG1RD_1LB---_0LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_06 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RG_0LG0LE_0LA0RF_0LC---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LG_0RG0RE_0RA0LF_0RC---_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_07 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RF_1LE1RB_0LA0LC_1LC0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LF_1RE1LB_0RA0RC_1RC0LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5236_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RG_0LF1LE_0LD1LE_1RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LG_0RF1RE_0RD1RE_1LA1LB_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_09 : ~halts (TM_from_str "1RB0LG_1RC1LE_0LD0LB_1RA1RE_1LF1RG_0LC1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_0RD0RB_1LA1LE_1RF1LG_0RC1RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_10 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LG1LD_0RE1LF_1RA1RE_---0LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RG1RD_0LE1RF_1LA1LE_---0RB_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_11 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LD0LC_1RE1RB_1RF0RG_0LA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_0RD0RC_1LE1LB_1LF0LG_0RA0LE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_12 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LA---_1RE0RA_1LF0RC_0LG0LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_1RA---_1LE0LA_1RF0LC_0RG0RE_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_13 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD1RA_1RE0LB_1RF---_0LC1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD1LA_1LE0RB_1LF---_0RC1RF_0LA0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD1RA_0LE0LB_1RA0LG_0RA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD1LA_0RE0RB_1LA0RG_0LA0RB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_15 : ~halts (TM_from_str "1RB0RB_1RC0RD_0RD---_1RE0RA_1LF1RC_0LG0LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_0LD---_1LE0LA_1RF1LC_0RG0RE_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_16 : ~halts (TM_from_str "1RB0RC_0LC0LG_0RD0LC_1RE---_1LF0RA_1LB1LE_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_0LD0RC_1LE---_1RF0LA_1RB1RE_0RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5236_17 : ~halts (TM_from_str "1RB0RC_1LB0RA_1RD1RD_1LE1LB_0LF0LD_1LA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LA_1LD1LD_1RE1RB_0RF0RD_1RA1RG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_18 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF1LD_0RB1LG_1RD0LE_---1RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF1RD_0LB1RG_1LD0RE_---1LA_1RE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_19 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RA1LD_1LE---_1RF0LG_0RG1LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LA1RD_1RE---_1LF0RG_0LG1RG_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5236_20 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LA1LD_0LE1LC_1RA0LE_---1RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RA1RD_0RE1RC_1LA0RE_---1LG_1RF0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_21 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1RF1RE_0RA0RG_0LC1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LD0RB_1LF1LE_0LA0LG_0RC1LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5236_22 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1RF1RE_0RA1RG_0LC1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LD0RB_1LF1LE_0LA1LG_0RC1LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5236_23 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB1LG_0RA1RE_1LE1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB1RG_0LA1LE_1RE1RB_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5236_24 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA0LD_0RE1RF_1LD0LB_1LG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA0RD_0LE1LF_1RD0RB_1RG1RF_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
