(* CTL7D_135.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 135) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_00 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_1RA0LA_1RB1RA_---1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_1LA0RA_1LB1LA_---1RG_0RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA---_0LF0LE_0RC0LD_0RG1LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA---_0RF0RE_0LC0RD_0LG1RD_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_135_02 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0RF_1RF0LE_1RA1LE_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD0LF_1LF0RE_1LA1RE_1LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_135_03 : ~halts (TM_from_str "1RB1LD_1RC0RD_1RD0LG_1RE1LA_1LF0RF_1RA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1LD0RG_1LE1RA_1RF0LF_1LA0RC_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LD1LC_1LA0RC_1RB1RF_0RG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RD1RC_1RA0LC_1LB1LF_0LG0RC_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_1LE1LA_1RG0LF_1LA0LF_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA---_1RE1RA_1LG0RF_1RA0RF_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1LB1LC_0RF1RC_1RG---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1RB1RC_0LF1LC_1LG---_1RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1LE1RC_1RF1RA_0RB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1RE1LC_1LF1LA_0LB0LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_1LE1LA_1RF0LC_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RG_1RE1RA_1LF0RC_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1RG_1RE0LE_1LA1LE_1RB0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA1LG_1LE0RE_1RA1RE_1LB0LD_---1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_135_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RB_0LA1RE_1RD1LA_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD0LB_0RA1LE_1LD1RA_1LG1RF_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RC_1RE1RB_1LA0LE_0RG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LC_1LE1LB_1RA0RE_0LG0RE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RG_1LE---_1LB0LC_0LG0LD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LG_1RE---_1RB0RC_0RG0RD_0LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RG_1LE---_1LB0LC_0LG0LD_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LG_1RE---_1RB0RC_0RG0RD_0LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RG_1LE---_1LB0LC_1RB0LD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LG_1RE---_1RB0RC_1LB0RD_0LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_135_15 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RB_1LE1LD_1LF0LG_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LB_1RE1RD_1RF0RG_0RA1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_135_16 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RB_1LE1LD_1RF0LG_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LB_1RE1RD_1LF0RG_0RA1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_17 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_1RE0LE_1LA1LE_1RB0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LG_1LE0RE_1RA1RE_1LB0LD_---1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_135_18 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RB_1LE1LD_1RF0LG_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LB_1RE1RD_1LF0RG_0RA1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_135_19 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0LE_1RF1LC_0LD0LF_1RB1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0RE_1LF1RC_0RD0RF_1LB1RE_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_135_20 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1RD_0RC0LE_1LD1LF_0LD1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA1LD_0LC0RE_1RD1RF_0RD1LB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_21 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RA_0LA0LE_1RF0LE_0RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LA_0RA0RE_1LF0RE_0LA---_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_22 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RE_1LE0LA_1RF0LA_1RD1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1LE_1RE0RA_1LF0RA_1LD1LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_23 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0LG_0RD0LC_---0RF_1RB1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0RG_0LD0RC_---0LF_1LB1LF_0RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_135_24 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD1RF_1LE0RC_1LA0LF_1RG0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD1LF_1RE0LC_1RA0RF_1LG0RD_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
