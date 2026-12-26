(* CTL7D_1953.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1953) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_00 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD0LC_0RE---_1LA1RE_0LE0LA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD0RC_0LE---_1RA1LE_0RE0RA_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_01 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RF_1LE0LG_1RA0LA_0LF0RE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1LF_1RE0RG_1LA0RA_0RF0LE_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1953_02 : ~halts (TM_from_str "1RB1LF_1RC0LB_1RD0LA_1LE0RF_---1LB_0RG1RF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1LD0RA_1RE0LF_---1RB_0LG1LF_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_03 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_0LF1LC_0RG0LA_1RF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RA_0RF1RC_0LG0RA_1LF0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_04 : ~halts (TM_from_str "1RB1LF_1RC1RC_0RD1RG_1RE0RF_1LA1LA_1LA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_0LD1LG_1LE0LF_1RA1RA_1RA0RE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_05 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_06 : ~halts (TM_from_str "1RB1LG_0LC0RA_1LC1LD_1RE0LA_0RB1RF_1RD---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_1RC1RD_1LE0RA_0LB1LF_1LD---_0LE0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_07 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD1LB_1LA0RF_1LF0RB_1RD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD1RB_1RA0LF_1RF0LB_1LD0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_08 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD1LE_1RE0LB_1LF1RB_0LB0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD1RE_1LE0RB_1RF1LB_0RB0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_09 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RB_0LE0LD_1RE1LF_0LA1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD1LB_0RE0RD_1LE1RF_0RA1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_10 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD1RA_0LD1RE_1LF---_1LF0LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1RD1LA_0RD1LE_1RF---_1RF0RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_11 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0RB_1LD1LE_0LA0LF_1LC---_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0LB_1RD1RE_0RA0RF_1RC---_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RA_0LE---_1LF0LB_1RA0LC_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LA_0RE---_1RF0RB_1LA0RC_0LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_13 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_1LE0LE_1RB0LF_1RC0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_1RE0RE_1LB0RF_1LC0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_14 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LA0LD_1LF0LE_1LB0RF_0RA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RA0RD_1RF0RE_1RB0LF_0LA0RD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1953_15 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD0RF_1LD1RB_1LF0LE_0LB0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_1LD0LF_1RD1LB_1RF0RE_0RB0RA_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_16 : ~halts (TM_from_str "1RB1LG_1LC---_1RE1LD_0LE0LA_0RF0LA_1RA0RC_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LE1RD_0RE0RA_0LF0RA_1LA0LC_0RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_17 : ~halts (TM_from_str "1RB1LG_1LC0LA_---1LD_1RE0LD_1RE0RF_1LA1RF_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_---1RD_1LE0RD_1LE0LF_1RA1LF_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_18 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RB1LD_0LE1LB_1LA---_1RA0LE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LB1RD_0RE1RB_1RA---_1LA0RE_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_19 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA1RE_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA1LE_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_20 : ~halts (TM_from_str "1RB1LG_1LC1LG_1RE0LD_1LB1LF_---0RF_1LD1RA_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1LE0RD_1RB1RF_---0LF_1RD1LA_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_21 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RA1LD_0LE0LG_0LF---_1LG0RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LA1RD_0RE0RG_0RF---_1RG0LG_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_22 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE0LD_1RC0LD_1LA0RF_1RA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LE0RD_1LC0RD_1RA0LF_1LA1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_23 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RA_1LE0LD_1RF0LE_1RF0RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LA_1RE0RD_1LF0RE_1LF0LB_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1953_24 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LA_0RE1RE_1LF1RD_1LA0RC_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RA_0LE1LE_1RF1LD_1RA0LC_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
