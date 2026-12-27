(* CTL7D_4922.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4922) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_00 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD0RD_1RE---_1LG0LF_1LB1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RG_1RD0LD_1LE---_1RG0RF_1RB1RE_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_01 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD---_1LE1LD_1LF0LE_1LA0RD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD---_1RE1RD_1RF0RE_1RA0LD_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_02 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0LD_1RE0LA_1RF0RC_0RB1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1LD0RD_1LE0RA_1LF0LC_0LB1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4922_03 : ~halts (TM_from_str "1RB0RG_1LB1RC_1LG1RD_1LE0LA_---0LF_0LD0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1RG1LD_1RE0RA_---0RF_0RD0RC_1LA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_04 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RE0LD_1LB1LB_0RF1RE_---1RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_1LE0RD_1RB1RB_0LF1LE_---1LA_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4922_05 : ~halts (TM_from_str "1RB0RG_1LC0LC_1LE0RD_1RA1LE_0LF0LE_1RD0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1RE0LD_1LA1RE_0RF0RE_1LD0RC_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_06 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD1RC_1LB1RA_0RD1LF_1RD0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD1LC_1RB1LA_0LD1RF_1LD0RB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_07 : ~halts (TM_from_str "1RB0RG_1LC0LF_---1LD_1RE0LB_1RG1LF_1LE0LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_---1RD_1LE0RB_1LG1RF_1RE0RE_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA0LD_1LE1RB_0LC0LF_0LD0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA0RD_1RE1LB_0RC0RF_0RD0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA0LD_1LE1RB_0LC0LF_1RE0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA0RD_1RE1LB_0RC0RF_1LE0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LC1LB_1RF0RA_1RA---_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RC1RB_1LF0LA_1LA---_0RF1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_1LB1LC_---1RF_1RB1RC_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_1RB1RC_---1LF_1LB1LC_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LG0LD_1LE1LA_0RF---_0LC0RB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RG0RD_1RE1RA_0LF---_0RC0LB_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0RD_1LA1LC_1RA1RF_0RC1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0LD_1RA1RC_1LA1LF_0LC1LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA1RD_1LE0RD_0LE0LC_1LC1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LA1LD_1RE0LD_0RE0RC_1RC1LF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4922_15 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LD_0RB1LE_0LA0LC_1RD1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LD0RD_0LB1RE_0RA0RC_1LD1LA_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_1RC0RA_1RG---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_1RC0RD_1LC0LA_1LG---_1RE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_17 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE0LD_1RC0RA_1RF0LB_0RG1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE0RD_1LC0LA_1LF0RB_0LG1LF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_18 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1RD_1LB1LE_1LB0LD_---1RA_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1LD_1RB1RE_1RB0RD_---1LA_1LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_19 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LD0LB_1RE1LD_0RF0LE_0RA0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0RD0RB_1LE1RD_0LF0RE_0LA0LC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_20 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_1LB0LD_1RA1LF_1LG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_1RB0RD_1LA1RF_1RG0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_21 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD1LD_1RE0LC_1LF0LD_1RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD1RD_1LE0RC_1RF0RD_1LA1LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_22 : ~halts (TM_from_str "1RB0RG_1LC1RG_---0LD_1LE0LD_0LF1LE_1RG0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_---0RD_1RE0RD_0RF1RE_1LG0RC_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4922_23 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_0LE0LA_0RF---_1RG0RA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1RD0RC_0RE0RA_0LF---_1LG0LA_0RF1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4922_24 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RC_1RE0LD_1LF0RA_0RB1LD_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LC_1LE0RD_1RF0LA_0LB1RD_1LG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
