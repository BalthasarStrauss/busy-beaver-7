(* CTL7D_5424.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5424) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_00 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RA_1LE0RE_0RF0LB_0LA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD0LA_1RE0LE_0LF0RB_0RA1LG_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RB_1LE0RB_1RF---_1LG0RE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0LB_1RE0LB_1LF---_1RG0LE_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_02 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1RA_1RE1RB_1LF---_0LD1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD1LA_1LE1LB_1RF---_0RD1RG_1RC1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5424_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_1LE1RD_1LA1LE_1RA1LA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_1RE1LD_1RA1RE_1LA1RA_0RA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_0RB0LE_1LC1LE_1LF0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LB_0LB0RE_1RC1RE_1RF0RA_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5424_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD---_1LE0RE_0RF0LB_0LB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0LD---_1RE0LE_0LF0RB_0RB0RG_1RF1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5424_06 : ~halts (TM_from_str "1RB0LG_1RC1RF_1RD1RG_0LE0RB_1RE1LD_1LA---_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1LD1LG_0RE0LB_1LE1RD_1RA---_0RD0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5424_07 : ~halts (TM_from_str "1RB0RA_0LC1LF_0RE1LD_0LC0LB_1RA1RG_---1LE_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RF_0LE1RD_0RC0RB_1LA1LG_---1RE_1LF0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_08 : ~halts (TM_from_str "1RB0RB_0RC0RD_0RD---_1LE1RA_1RF0LB_1LF1LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_0LD---_1RE1LA_1LF0RB_1RF1RG_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_09 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RB1LC_1RF0RG_0RC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LB1RC_1LF0LG_0LC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_10 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD1RA_1LE1LC_0RC1LG_0RC1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD1LA_1RE1RC_0LC1RG_0LC1LF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_11 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LD1RA_0LE1LC_0RF---_1RB1RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_0RD1LA_0RE1RC_0LF---_1LB1LG_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_1RF0LD_1LA0LA_1RA1RG_---1RD_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1LF0RD_1RA0RA_1LA1LG_---1LD_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5424_13 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD---_1RG1LE_1RD0LF_0LD1RC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1RD---_1LG1RE_1LD0RF_0RD1LC_0LA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_14 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LA---_1LE1RA_1RF0LB_1LF1LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RA---_1RE1LA_1LF0RB_1RF1RG_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_15 : ~halts (TM_from_str "1RB0RB_1RC0RD_1RD---_1LE1LG_1LF0LF_0LB0RE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1LD---_1RE1RG_1RF0RF_0RB0LE_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_16 : ~halts (TM_from_str "1RB0RB_1RC0RG_0RD---_1LD1LE_1RG0LF_1RD0LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_0LD---_1RD1RE_1LG0RF_1LD0RB_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_17 : ~halts (TM_from_str "1RB0RC_0LA0RA_1RD0LE_1LE0RF_1LC0LD_1RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LA_1LD0RE_1RE0LF_1RC0RD_1LA1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_18 : ~halts (TM_from_str "1RB0RC_0LC1LE_---1RD_1LB0LB_1LF1LE_0RG0LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RE_---1LD_1RB0RB_1RF1RE_0LG0RE_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_19 : ~halts (TM_from_str "1RB0RC_0LC1LE_---1RD_1LE0LE_1LF1LE_0RG0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RE_---1LD_1RE0RE_1RF1RE_0LG0RB_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_20 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD1RG_1LE1LD_0RF0LF_1RB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_0LD1LG_1RE1RD_0LF0RF_1LB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5424_21 : ~halts (TM_from_str "1RB0RC_1LC---_1LD1RA_1LE1LD_1RG0LF_0RG0LC_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RD1LA_1RE1RD_1LG0RF_0LG0RC_1LC1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5424_22 : ~halts (TM_from_str "1RB0RC_1LC0LC_1LD1RA_1RE1LG_---0RF_1RC0RD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1RD1LA_1LE1RG_---0LF_1LC0LD_0LB0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_23 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_1LE1LB_1LF0LB_0LG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LA0RD_1RE1RB_1RF0RB_0RG0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5424_24 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_1LE1LG_1LF0LB_1RB0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LA0RD_1RE1RG_1RF0RB_1LB0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
