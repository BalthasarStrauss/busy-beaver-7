(* CTL7D_316.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 316) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_0RD0RA_1LE0LE_1LA0LD_0LD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_0LD0LA_1RE0RE_1RA0RD_0RD1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RA_1LE1LF_1RD1RA_1LA0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LA_1RE1RF_1LD1LA_1RA0RA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_02 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD1RD_1LE0RF_1LA1LE_---0RG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD1LD_1RE0LF_1RA1RE_---0LG_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_03 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA0LA_0RG0RF_1RB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA0RA_0LG0LF_1LB0RF_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_04 : ~halts (TM_from_str "1RB0LD_0RC1LD_1RD0RA_1LE1LE_1RF1LA_---1RG_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1LD0LA_1RE1RE_1LF1RA_---1LG_0LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_316_05 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RA_1LB1RF_1LF0RC_0RA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LA_1RB1LF_1RF0LC_0LA1RG_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_06 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LB1RD_0RE1LG_1LA1RD_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RB1LD_0LE1RG_1RA1LD_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_07 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RB_1RE1LC_1LB1LA_0LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LB_1LE1RC_1RB1RA_0RA1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_08 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0LG_0RE0LE_1LC1RF_1RC0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0RG_0LE0RE_1RC1LF_1LC0LF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_09 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RC_0LE1LF_1LA1LE_0LG0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LC_0RE1RF_1RA1RE_0RG0LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_10 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0LB_1RE1LG_1LF1LC_0RE1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0RB_1LE1RG_1RF1RC_0LE1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_11 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0LF_0LE0LF_1LA1LE_0LG0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0RF_0RE0RF_1RA1RE_0RG0LC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_12 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0LG_0LE1LF_1LA1LE_---0RG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0RG_0RE1RF_1RA1RE_---0LG_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_316_13 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1RE1LG_0LF---_0RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1LE1RG_0RF---_0LA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_14 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1LF_1RE0LA_1RB1RF_0RB0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1RF_1LE0RA_1LB1LF_0LB0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_15 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_---0LE_0LF1LC_1RF0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LA_---0RE_0RF1RC_1LF0LG_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_16 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD0LE_1LA0LG_1RE1RF_0RA---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_0RD0RE_1RA0RG_1LE1LF_0LA---_1LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_17 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD0LG_1LA0LG_1RE1RF_0RA---_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_0RD0RG_1RA0RG_1LE1LF_0LA---_1RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_18 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LE0RF_0LG1RB_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RE0LF_0RG1LB_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_19 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1LD_1LA0LC_1RE1RF_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1RD_1RA0RC_1LE1LF_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_20 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_0LE0RF_1RB1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_0RE0LF_1LB1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_21 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_0LF0RC_---0RA_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_0RF0LC_---0LA_0LD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_22 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_0LF0RC_---0RA_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_0RF0LC_---0LA_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_23 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0RE_1LA0RF_1RC0LG_1LD---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD0LE_1RA0LF_1LC0RG_1RD---_1RG1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_316_24 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RB_1LA1LD_0LF1RF_0RG1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LB_1RA1RD_0RF1LF_0LG1LB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
