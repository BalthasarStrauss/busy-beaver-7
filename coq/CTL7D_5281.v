(* CTL7D_5281.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5281) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_00 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1RG_0RF1LE_1LD0LB_---1LB_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB1LG_0LF1RE_1RD0RB_---1RB_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5281_01 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD1LC_1LA0LC_1RB1RF_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD1RC_1RA0RC_1LB1LF_0LG0LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_02 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_0RE0LD_1LB1RF_1RA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RD1LC_0LE0RD_1RB1LF_1LA0LE_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_03 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RD1LB_0RE0RA_---1RA_0LA1RG_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1LD1RB_0LE0LA_---1LA_0RA1LG_0LD0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_04 : ~halts (TM_from_str "1RB0RF_0LC1RG_0RD1LC_0RE1LB_---1LF_1LG1RD_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LG_0LD1RC_0LE1RB_---1RF_1RG1LD_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_05 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1LE_1LE---_0RB1LF_1LE0LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1RE_1RE---_0LB1RF_1RE0RG_0RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_06 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD1RA_1LE1RG_1LF0LE_0RC0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_0RD1LA_1RE1LG_1RF0RE_0LC0RF_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5281_07 : ~halts (TM_from_str "1RB0RF_1LC---_0LE0LD_1LC0RD_1LF0LD_1RG1RF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE0RD_1RC0LD_1RF0RD_1LG1LF_0LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1RC_1LA1LE_0LF0LE_0RB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1LC_1RA1RE_0RF0RE_0LB1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG0LD_1LE0LA_1RB1RA_1LB0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RG0RD_1RE0RA_1LB1LA_1RB0RF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_0RE0LC_0LF1LB_1RG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_0LE0RC_0RF1RB_1LG1LB_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5281_11 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1RC_0LE1RA_1LG1RF_1LE0RD_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD1LC_0RE1LA_1RG1LF_1RE0LD_0RA1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RD_1RA1LE_0LB1LB_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LD_1LA1RE_0RB1RB_1LC1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RA_0LA0LE_0LA1LD_0LE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LA_0RA0RE_0RA1RD_0RE0LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_14 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD1LA_1RE0LC_1LD0RG_0LC1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD1RA_1LE0RC_1RD0LG_0RC1RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_15 : ~halts (TM_from_str "1RB0RG_0LB0LC_1LD0RF_1LE0LF_1RF0LA_1LD1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB0RC_1RD0LF_1RE0RF_1LF0RA_1RD1LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_16 : ~halts (TM_from_str "1RB0RG_0LC0LA_0LD1LC_1RE1LG_0RF---_1RA0RC_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_0RD1RC_1LE1RG_0LF---_1LA0LC_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5281_17 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LA1LD_0LE0RB_0LB1RF_---1RC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_1RA1RD_0RE0LB_0RB1LF_---1LC_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_18 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RD0LB_0RE0LB_1LF---_1RA0LD_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1LD0RB_0LE0RB_1RF---_1LA0RD_0LF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_19 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LG1LD_1RE0LF_0RA0RD_1LD0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_0RG1RD_1LE0RF_0LA0LD_1RD0RB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE1RC_1RF0LC_1RB0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE1LC_1LF0RC_1LB0LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_21 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RF1RD_1LE1LD_1LB0LB_0RA1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LF1LD_1RE1RD_1RB0RB_0LA1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_22 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0RA_0LA1RE_0LF0RD_0LD1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RB0LA_0RA1LE_0RF0LD_0RD1RF_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5281_23 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1LB_---1LE_0LG0LF_0LE1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD1RB_---1RE_0RG0RF_0RE1RF_1LA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5281_24 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LF0LE_0LA1LD_1RB0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LA_0RF0RE_0RA1RD_1LB0RA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
