(* CTL7D_632.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 632) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_00 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE0RD_1LB0RG_1LF0LB_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE0LD_1RB0LG_1RF0RB_1LG0LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_01 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE1LD_0LE---_1RF0LB_0RA0RF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE1RD_0RE---_1LF0RB_0LA0LF_0RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_02 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE1LD_0LE---_1RF0LB_0RA0RF_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE1RD_0RE---_1LF0RB_0LA0LF_0RC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_03 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE1LD_1RA1LC_1RF1RB_1RA1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE1RD_1LA1RC_1LF1LB_1LA1LE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_04 : ~halts (TM_from_str "1RB0RE_0LC0LG_1RE0LD_1LE1LF_1RA0LD_0LB---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1LE0RD_1RE1RF_1LA0RD_0RB---_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_05 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LD1LC_1LA1LE_1RF1LC_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_0RD1RC_1RA1RE_1LF1RC_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_632_06 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LD1LC_1RA1LC_1RF1LE_---0RG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_0RD1RC_1LA1RC_1LF1RE_---0LG_1LD1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_07 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LG1LD_1LE0RD_0LF0LD_1LA1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_0RG1RD_1RE0LD_0RF0RD_1RA1RC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_08 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LA1LD_1LB0RF_0RD1LF_1LG0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RA1RD_1RB0LF_0LD1RF_1RG0RF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_632_09 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1LC_1RB0LG_1RF0RC_0RC---_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RD1RC_1LB0RG_1LF0LC_0LC---_0RD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_10 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF0RD_1LE0LD_1LC1LD_1RG0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RF0LD_1RE0RD_1RC1RD_1LG0RB_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_11 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LG1LD_1RA0LD_1RF---_0RC0LD_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RG1RD_1LA0RD_1LF---_0LC0RD_0RG1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_12 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RD1LD_1LE0LF_1RA1RE_0LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LB_1LD1RD_1RE0RF_1LA1LE_0RG1RD_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_13 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RE1LD_1LE0RA_0RF1LG_1RD0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LB_1LE1RD_1RE0LA_0LF1RG_1LD0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_14 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RA1LD_1LE0LG_0LF0LD_1LA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LC_0LA1RD_1RE0RG_0RF0RD_1RA0LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_15 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RA1LD_1LE0LG_1LF0LD_0RD0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LC_0LA1RD_1RE0RG_1RF0RD_0LD0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_16 : ~halts (TM_from_str "1RB0RE_0LC0RC_1RF1LD_1LE1LF_1RA0LD_0RG0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LC_1LF1RD_1RE1RF_1LA0RD_0LG0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_17 : ~halts (TM_from_str "1RB0RE_0LC0RD_---1LD_0LE1LD_1RF0LF_1RG1LB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_---1RD_0RE1RD_1LF0RF_1LG1RB_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_632_18 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LD1LC_1RA1RG_---1RF_1RA0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_1RD1RC_1LA1LG_---1LF_1LA0LD_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_19 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LD1LC_1LE0LG_1RA1LF_0RF0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LE_1RD1RC_1RE0RG_1LA1RF_0LF0RD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_20 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LF1LD_0RA0LG_1LB1RA_1LA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LE_1RF1RD_0LA0RG_1RB1LA_1RA0RA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_21 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LF1LD_0RB0LG_1LB1RA_1LA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LE_1RF1RD_0LB0RG_1RB1LA_1RA0RA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_22 : ~halts (TM_from_str "1RB0RE_0LC0RF_---1LD_1RE0LG_1RA0LB_0LD0LF_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_---1RD_1LE0RG_1LA0RB_0RD0RF_1RF1RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_632_23 : ~halts (TM_from_str "1RB0RE_0LC0RF_0LD1RD_1LA0LG_1LD0RF_1LB1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_0RD1LD_1RA0RG_1RD0LF_1RB1LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_632_24 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1LC_1RA0LD_1RB0RD_1RG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1RC_1LA0RD_1LB0LD_1LG1RD_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
