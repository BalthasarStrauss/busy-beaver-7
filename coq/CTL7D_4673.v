(* CTL7D_4673.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4673) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_00 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RE_1LE1RD_0RD1LF_1LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LE_1RE1LD_0LD1RF_1RA0RE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_01 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LE1LD_1LB1LC_0RF1LB_0RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RE1RD_1RB1RC_0LF1RB_0LA0LG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4673_02 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0LC_1RE1RA_1LF1RD_1RA1RG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD0RC_1LE1LA_1RF1LD_1LA1LG_1RC1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_03 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RA0LD_1LE0LF_1RA1LE_0LG1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LA0RD_1RE0RF_1LA1RE_0RG1RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_1RF1RA_1LA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_1LF1LA_1RA0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_05 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LB_1RA1LC_1LB1RA_0LG1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD0RB_1LA1RC_1RB1LA_0RG1RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_06 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LE1LD_1LB1RA_1RF0LD_0RF0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RE1RD_1RB1LA_1LF0RD_0LF0LA_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_07 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0LF_0RF1RG_0LA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0RF_0LF1LG_0RA0LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0LG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_0RG0RB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4673_09 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LG_0RF1LA_1RF1RE_1LG1LD_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RG_0LF1RA_1LF1LE_1RG1RD_0LE0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_10 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD1RG_1LE1LD_0LF1LE_0RB1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD1LG_1RE1RD_0RF1RE_0LB1RF_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_11 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LA_1RE1LG_1RF1LE_1LB0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RA_1LE1RG_1LF1RE_1RB0LE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_0LE0RD_0LC1LG_1LD1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_0RE0LD_0RC1RG_1RD1RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_1RG0LB_1RB1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_1LG0RB_1LB1LD_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_15 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE1LD_0RB0LC_1RA0LE_0RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE1RD_0LB0RC_1LA0RE_0LG1LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_16 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RC_0RA0LE_0LE1RF_1RC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LC_0LA0RE_0RE1LF_1LC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_17 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RB_0LE1LF_1LF0LD_0RB0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD1LB_0RE1RF_1RF0RD_0LB0RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4673_18 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_1LF0LA_1LC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_1RF0RA_1RC1RG_---0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_19 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RB_1LA1RF_0RD1LE_0RG1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LB_1RA1LF_0LD1RE_0LG1LC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_20 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD---_1LA1LE_0RF0LD_0RA1RG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0RD---_1RA1RE_0LF0RD_0LA1LG_1RG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_21 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_1LC1LE_0LG1LF_1LA0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_1RC1RE_0RG1RF_1RA0RD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_22 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LC1RD_0RG1RE_0RF0LA_1LA1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RE_1RC1LD_0LG1LE_0LF0RA_1RA1LF_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_23 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_1RE0LG_0RB1RE_---0RG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RF_1LE0RG_0LB1LE_---0LG_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4673_24 : ~halts (TM_from_str "1RB1LC_0RC1RB_0LD0LF_1RE0LG_1LF1RE_0RD1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_0RD0RF_1LE0RG_1RF1LE_0LD1RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
