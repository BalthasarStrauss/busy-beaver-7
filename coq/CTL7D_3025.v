(* CTL7D_3025.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3025) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1LF1RF_0RC0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1RF1LF_0LC0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_01 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE1LD_0LC0RF_0RA1LD_1RG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1LE1RD_0RC0LF_0LA1RD_1LG0RD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3025_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_---0LD_0LE0LF_1RA0RA_1LD1LG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_---0RD_0RE0RF_1LA0LA_1RD1RG_1LE1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LA_1RF---_0RC0LB_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_0RB1RA_1LF---_0LC0RB_0RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_04 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RD0RA_1RG1RF_1RA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_1LD0LA_1LG1LF_1LA0RB_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_05 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RA1LD_0LB1LF_0RA1RA_1LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LA1RD_0RB1RF_0LA1LA_1RG0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_06 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RA0LD_1RA1LB_---0RF_1RA1RG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LA0RD_1LA1RB_---0LF_1LA1LG_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_07 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RA1LD_1LC0LC_0RG1RF_0RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LA1RD_1RC0RC_0LG1LF_0LA1RA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_08 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_1LA0RB_1RG1LF_0LB0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_1RA0LB_1LG1RF_0RB0RF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE0LG_1RB0LC_0RA---_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LA0RD_1RE0RG_1LB0RC_0LA---_0RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LE1LG_1RB0LC_0RA---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LA0RD_1RE1RG_1LB0RC_0LA---_1LE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_11 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RA0LD_1LE0LE_0RF0LC_0LG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0LA0RD_1RE0RE_0LF0RC_0RG1LC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_12 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RF_1LG0RA_0LC1RD_1LC1LB_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LF_1RG0LA_0RC1LD_1RC1RB_0LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_13 : ~halts (TM_from_str "1RB1RE_1RC1LA_1LD1LA_1RF0LC_---0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_1RD1RA_1LF0RC_---0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3025_14 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RA_0RA0LA_1RF0RG_1RC0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LA_0LA0RA_1LF0LG_1LC0RF_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_15 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_0LE0RC_0RF0LG_1LB1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_0RE0LC_0LF0RG_1RB1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_16 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RE0LD_1LC---_1RG0LF_1LE1LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_0LE0RD_1RC---_1LG0RF_1RE1RB_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_17 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RG_1LE1LA_1RD0LB_0RD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD1LG_1RE1RA_1LD0RB_0LD0LA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_18 : ~halts (TM_from_str "1RB1RF_0RC0RE_0LD0LF_1LE0LD_1RE0RA_1LC0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_0RD0RF_1RE0RD_1LE0LA_1RC0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_19 : ~halts (TM_from_str "1RB1RF_0RC1LA_1RD0LD_0RE1LG_1LA0RF_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1LD0RD_0LE1RG_1RA0LF_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_20 : ~halts (TM_from_str "1RB1RF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_21 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD---_1LE1LG_1RA0LD_1RE0RE_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LC_1LD---_1RE1RG_1LA0RD_1LE0LE_1RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_22 : ~halts (TM_from_str "1RB1RF_1LC---_1RB1LD_1LE0LC_0RA1LG_1LC1RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LB1RD_1RE0RC_0LA1RG_1RC1LE_1LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3025_23 : ~halts (TM_from_str "1RB1RF_1LC---_1RF0LD_1RE1RG_1LE0LC_0RA0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LF0RD_1LE1LG_1RE0RC_0LA0LG_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3025_24 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0RD_1LA0RE_1LD1RA_1RG---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0LD_1RA0LE_1RD1LA_1LG---_1LG1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
