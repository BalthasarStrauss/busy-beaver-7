(* CTL7D_5186.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5186) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD1LD_1LC0LE_0LG1LA_0RB1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD1RD_1RC0RE_0RG1RA_0LB1RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_0RE0LC_1RB1LB_1RG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_0LE0RC_1LB1RB_1LG0RD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE1LD_1LC0LC_0RA0LC_0RG0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE1RD_1RC0RC_0LA0RC_0LG0RF_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_03 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA0LB_0RA1RE_0RB1LG_1RG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA0RB_0LA1LE_0LB1RG_1LG1RB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_04 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD1LB_1RE0LC_---1LF_0RD0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD1RB_1LE0RC_---1RF_0LD0RG_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_05 : ~halts (TM_from_str "1RB0RF_1RC1RD_0LB1RB_1RE---_1LF0RA_1LG0LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_0RB1LB_1LE---_1RF0LA_1RG0RF_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_06 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RD0LB_0RE0RA_1LC0RF_1RE1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1LD0RB_0LE0LA_1RC0LF_1LE1LF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_07 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RE1LA_0LF1LB_0LB---_1RG0LA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1LE1RA_0RF1RB_0RB---_1LG0RA_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_08 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA0LF_1RE0RA_1LF0RC_0LC0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA0RF_1LE0LA_1RF0LC_0RC0RE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5186_09 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD---_0LE1RA_1LF0LC_1RB1LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD---_0RE1LA_1RF0RC_1LB1RC_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5186_10 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD---_0LE1RG_1LG0RF_1LD0RB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD---_0RE1LG_1RG0LF_1RD0LB_1LA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_11 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RE_0LE0RC_0LF0LD_1RA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LE_0RE0LC_0RF0RD_1LA0RF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_12 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RE_0LE0RC_0LF0LD_1RA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LE_0RE0LC_0RF0RD_1LA0RF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_13 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RD0LC_0LE0RE_0RF0LB_1RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LD0RC_0RE0LE_0LF0RB_1LA0LE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LD_1LE---_1LF1RF_0LG0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1RD_1RE---_1RF1LF_0RG0RC_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_15 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RF1RD_1LE1LB_1RA0LF_0LD0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_0LF1LD_1RE1RB_1LA0RF_0RD0RE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_16 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RF1LD_1LE1LD_1LB0LB_0RA1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LF1RD_1RE1RD_1RB0RB_0LA1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_17 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LD_0RA1RD_1LF1LE_1LB0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_1LD0RD_0LA1LD_1RF1RE_1RB0RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_18 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LA0LD_1LE1RG_0RF0LC_1RA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0RA0RD_1RE1LG_0LF0RC_1LA1LF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_19 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RB1RD_0LA1LE_1RA0LF_1LC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0LB1LD_0RA1RE_1LA0RF_1RC0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_20 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LA0LD_1LE1RG_0RF0LC_1RA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RA0RD_1RE1LG_0LF0RC_1LA1LF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5186_21 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RC_0LE1RA_1LF0RE_0LA1LD_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LC_0RE1LA_1RF0LE_0RA1RD_1RE0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_22 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RA_0LA0LE_0LA0RF_0LC---_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LA_0RA0RE_0RA0LF_0RC---_0RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_23 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RF_0LA0LE_0LA1LD_1RB---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LF_0RA0RE_0RA1RD_1LB---_0RE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5186_24 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_0LA0LE_1RD1LD_0LB---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LF_0RA0RE_1LD1RD_0RB---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
