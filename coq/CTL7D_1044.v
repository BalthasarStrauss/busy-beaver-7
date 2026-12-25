(* CTL7D_1044.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1044) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_00 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LA0LD_1LA1LA_0RF0RG_1RD0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RA0RD_1RA1RA_0LF0LG_1LD0LC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1044_01 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LF0LD_1LA0RB_1RD0LG_1LE0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RF0RD_1RA0LB_1LD0RG_1RE0LC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1044_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RG_0LE1LC_0RA1LE_0LE1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LG_0RE1RC_0LA1RE_0RE1RA_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1LF_1LE---_1LA0LC_0RG1LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1RF_1RE---_1RA0RC_0LG1RA_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_04 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RA_1RE0LF_0LF---_1RD1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LA_1LE0RF_0RF---_1LD1RG_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_05 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LF_0RE0RG_1RF0RC_1LA1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RF_0LE0LG_1LF0LC_1RA1RA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_06 : ~halts (TM_from_str "1RB1LC_1LA---_0RD1LF_1LD1RE_1RA1RC_1RG0LF_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0LD1RF_1RD1LE_1LA1LC_1LG0RF_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_07 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LG_1RE1LB_---0RF_1LC1RD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RG_1LE1RB_---0LF_1RC1LD_1RB0LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_08 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LG_0RF0LE_0LD1RA_1LE---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RG_0LF0RE_0RD1LA_1RE---_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LA_1RE1LF_1RB1RB_1RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RA_1LE1RF_1LB1LB_1LB0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LA_1RB1RC_1RD0RF_0RG0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RA_1LB1LC_1LD0LF_0LG0RE_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LA_1RB1RC_1RD0RF_1RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RA_1LB1LC_1LD0LF_1LG0RE_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1044_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LA_1LE1RD_1RB0RF_1RG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RA_1RE1LD_1LB0LF_1LG1LE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LA_---0LE_1LA1RF_0RE1RG_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RA_---0RE_1RA1LF_0LE1LG_0LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LG_0RF0LE_0RE0RC_1RC---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RG_0LF0RE_0LE0LC_1LC---_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1044_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LG_1RE0RB_1RF1RG_1RG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RG_1LE0LB_1LF1LG_1LG---_1RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_16 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RB0LF_1RC0RB_---1LG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LB0RF_1LC0LB_---1RG_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_17 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG0LD_1LE1LA_0RF0RC_1LD1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG0RD_1RE1RA_0LF0LC_1RD1LF_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_18 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB1LD_1RE1LC_---0LA_1RG1RE_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB1RD_1LE1RC_---0RA_1LG1LE_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_19 : ~halts (TM_from_str "1RB1LC_1LC1LF_---1LD_0RE1LB_1RA0RB_1RG0LF_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_---1RD_0LE1RB_1LA0LB_1LG0RF_0LE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_20 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1RG0RE_1LC1RA_0RG0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1LG0LE_1RC1LA_0LG0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_21 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LG1LA_1LD0RE_1LF1RA_0RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RG1RA_1RD0LE_1RF1LA_0LA1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_22 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RA1LD_0LC0LG_0LD1RF_0RD---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LA1RD_0RC0RG_0RD1LF_0LD---_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_23 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0RF_1LE0LA_0LE1LD_0RB0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_0LD0LF_1RE0RA_0RE1RD_0LB0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1044_24 : ~halts (TM_from_str "1RB1LC_1RC1LE_0RD0RF_1LE0LA_0LE1LD_0RB1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_0LD0LF_1RE0RA_0RE1RD_0LB1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
