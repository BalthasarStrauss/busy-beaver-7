(* CTL7D_4990.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4990) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RG0RD_0LE1RE_1RF1RC_1LA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LG0LD_0RE1LE_1LF1LC_1RA0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LB_1LC0RE_0RA1LG_0LE1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RB_1RC0LE_0LA1RG_0RE1RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4990_02 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LD0LC_1RE0LA_1RF1RD_1LE1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RD0RC_1LE0RA_1LF1LD_1RE1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4990_03 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LD0LC_1RE0RB_1RF1RD_0LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RD0RC_1LE0LB_1LF1LD_0RA1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_04 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RE_1RE0LD_0LA1RG_1RG0LE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LE_1LE0RD_0RA1LG_1LG0RE_1RA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_05 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RC_1LF0LE_1LG1RD_1RB0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1LC_1RF0RE_1RG1LD_1LB0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_06 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD1RA_1RC1LE_0LF1LD_1LD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD1LA_1LC1RE_0RF1RD_1RD0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_07 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RF_1LE0RE_0LA0LB_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0LD0LF_1RE0LE_0RA0RB_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_08 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0RF_1LE0RE_0LA1LA_1LA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0LF_1RE0LE_0RA1RA_1RA1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_09 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0RF_1LE1RB_0LA---_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0LF_1RE1LB_0RA---_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_10 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RC_0RF1LE_0RG1RA_1LA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LC_0LF1RE_0LG1LA_1RA0RA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_11 : ~halts (TM_from_str "1RB1LF_1RC0RF_1RD---_1LE0RA_1LF1LA_0LG0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1LD---_1RE0LA_1RF1RA_0RG0RE_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_1RE0LD_0LA1RF_0LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_1LE0RD_0RA1LF_0RC0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_1RE0LE_1LF0LE_0LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_1LE0RE_1RF0RE_0RD0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_14 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0LG_---0LE_1LF1LF_1LA0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0RG_---0RE_1RF1RF_1RA0RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_15 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1LE1RA_1RF0LE_1LD0RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD---_1RE1LA_1LF0RE_1RD0LD_1RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_16 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1LE1RA_1RF0LE_1LG0RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD---_1RE1LA_1LF0RE_1RG0LD_1RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_17 : ~halts (TM_from_str "1RB1LG_0LC0LE_0RF1LD_1LA1RG_0LB1LB_1RC---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_0LF1RD_1RA1LG_0RB1RB_1LC---_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_18 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_0LE0LA_1RA1RE_---0RA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RC_0RE0RA_1LA1LE_---0LA_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_19 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA1LB_0RF1RE_1LC0RD_1RB1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1RA1RB_0LF1LE_1RC0LD_1LB1RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4990_20 : ~halts (TM_from_str "1RB1LG_0LC1RC_1RB0RD_1RE---_1LF0LB_1LA0LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LC_1LB0LD_1LE---_1RF0RB_1RA0RF_0RF0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_21 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LD1RC_1LA0LE_1RF0RE_0RC---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_0RD1LC_1RA0RE_1LF0LE_0LC---_0RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_22 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RC1LD_0RE0LA_---1RA_1LC1RD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_0LC1RD_0LE0RA_---1LA_1RC1LD_0LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4990_23 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_1LE0RF_0LA0LG_1RD0RG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LF_1RE0LF_0RA0RG_1LD0LG_0RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4990_24 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE0RF_0LA0LD_0RA0LB_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1RE0LF_0RA0RD_0LA0RB_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
