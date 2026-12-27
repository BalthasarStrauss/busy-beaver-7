(* CTL7D_4872.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4872) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_00 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RE1RD_1LA1RG_1RF1RD_---1RC_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LE1LD_1RA1LG_1LF1LD_---1LC_1RF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_01 : ~halts (TM_from_str "1RB1LB_0LC0LA_1LF1RD_1RE---_1LA0LB_0RG1RF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1RF1LD_1LE---_1RA0RB_0LG1LF_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_02 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD1LC_1RE0RC_1RF1RE_1LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RF_1LD1RC_1LE0LC_1LF1LE_1RG0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_03 : ~halts (TM_from_str "1RB1LB_0LC0RF_---1LD_1RE1LF_0LA1RA_1RB0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_---1RD_1LE1RF_0RA1LA_1LB0RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_04 : ~halts (TM_from_str "1RB1LB_0LC1LD_---1LA_1LE1LE_1RF0LA_0LA1RG_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_---1RA_1RE1RE_1LF0RA_0RA1LG_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_05 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LA0RD_1LE1RC_0LF0LE_1LC1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LG_1RA0LD_1RE1LC_0RF0RE_1RC1LD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_06 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD---_1LE1RG_1LF0LF_1LG0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD---_1RE1LG_1RF0RF_1RG0RE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_07 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RC_1LA0RC_0LB1LF_1LG1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD1LC_1RA0LC_0RB1RF_1RG1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_08 : ~halts (TM_from_str "1RB1LB_0RC1RC_1RD0LE_1LE0RG_1LC0LF_0RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LC_1LD0RE_1RE0LG_1RC0RF_0LA0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_09 : ~halts (TM_from_str "1RB1LB_1LA1LC_---1LD_0LE0LD_0RF0RG_1RF0RE_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_---1RD_0RE0RD_0LF0LG_1LF0LE_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_10 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0LB_1RG0RE_0LE1RF_1RC---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD0RB_1LG0LE_0RE1LF_1LC---_1LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4872_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA0RD_1RF1LE_0LD---_0RB0RG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_0RA0LD_1LF1RE_0RD---_0LB0LG_0LC1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_12 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1RB1RE_0LC0RF_1RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_1LB1LE_0RC0LF_1LG1LD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4872_13 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LA0RD_1RE1LD_---1RF_1LA0RC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_0RA0LD_1LE1RD_---1LF_1RA0LC_1RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_14 : ~halts (TM_from_str "1RB1LB_1LC1RB_---1LD_1RE0LF_0RD1RB_0LD1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LB_---1RD_1LE0RF_0LD1LB_0RD1RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_15 : ~halts (TM_from_str "1RB1LB_1LC1RC_0LD1LD_0LE0LC_0RF1LG_1RE---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_0RD1RD_0RE0RC_0LF1RG_1LE---_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_16 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1RD0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1LD0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_17 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LD0LC_1LE0LF_1RA---_1RG1LD_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1RD0RC_1RE0RF_1LA---_1LG1RD_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_18 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LD1RE_0LE1LD_0RF0LG_1RC0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RD1LE_0RE1RD_0LF0RG_1LC0LG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_19 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_0RG0LE_0RF1LE_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_0LG0RE_0LF1RE_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_20 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1LE0LE_0LA1LE_0RG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1RE0RE_0RA1RE_0LG0RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_21 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1LE0LE_0LA1LE_0RG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1RE0RE_0RA1RE_0LG0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_22 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1LE0LE_0LA1LE_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1RE0RE_0RA1RE_1LG1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_23 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD0RC_0LF0RE_1LG0RF_1LF0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD0LC_0RF0LE_1RG0LF_1RF0RA_---1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4872_24 : ~halts (TM_from_str "1RB1LB_1RC1LG_0LD0RF_1LE1LD_0LA0LC_1RC1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RG_0RD0LF_1RE1RD_0RA0RC_1LC1LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
