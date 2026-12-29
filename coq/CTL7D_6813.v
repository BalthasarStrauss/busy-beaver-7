(* CTL7D_6813.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6813) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_00 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RF1LD_1LE0LD_0LC1LG_1RA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_0LF1RD_1RE0RD_0RC1RG_1LA0LE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_01 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RF1LD_1LE0LD_0LC1LG_1RA0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_0LF1RD_1RE0RD_0RC1RG_1LA0LF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_02 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA0RD_1RE0LG_1LF1RD_1LB0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_1LA0LD_1LE0RG_1RF1LD_1RB0RF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6813_03 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RC1RD_0LB1RE_---1RF_1LG0RA_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1LC1LD_0RB1LE_---1LF_1RG0LA_0RA0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_04 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RF1LD_1LE0LD_1RB0LG_1RF0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1LF1RD_1RE0RD_1LB0RG_1LF0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_05 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_1RE0LB_1LF1RE_1RA1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RD1RC_1LE0RB_1RF1LE_1LA1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_06 : ~halts (TM_from_str "1RB0RF_0LC1RC_1LE1RD_0RB0LA_0LF1LC_0RD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1RE1LD_0LB0RA_0RF1RC_0LD1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_07 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LE0LE_0RC1LD_1RG1RA_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RE0RE_0LC1RD_1LG1LA_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_08 : ~halts (TM_from_str "1RB0RF_0RC0LA_0LD1RD_1LE1RB_0LF1LD_0RB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_0RD1LD_1RE1LB_0RF1RD_0LB1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RB0RD_1RG0LC_1LF0LC_1RE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LB0LD_1LG0RC_1RF0RC_1LE0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6813_10 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RD1LD_1LB1RE_0RA0LD_1LG0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LD1RD_1RB1LE_0LA0RD_1RG0LB_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6813_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_1RE1RG_1LE0LF_1RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_1LE1LG_1RE0RF_1LA0LG_0LC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_12 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD---_1RD1LE_0LC1LA_0RG0RF_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD---_1LD1RE_0RC1RA_0LG0LF_1RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_13 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RC_---1LE_0RF1LB_1RG1RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1LC_---1RE_0LF1RB_1LG1LA_1LA0LD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_14 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LC0LD_1RA0RE_1LD1RA_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RC0RD_1LA0LE_1RD1LA_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_15 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RG_1LE0LE_1LA0LD_0RB---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LG_1RE0RE_1RA0RD_0LB---_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_16 : ~halts (TM_from_str "1RB0RF_1RC0RC_0LD0RD_0RA1LE_1LF0LE_0LD1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_0RD0LD_0LA1RE_1RF0RE_0RD1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_17 : ~halts (TM_from_str "1RB0RG_0LC0LA_1LD1LC_1RE0LB_0RG1RF_---1RE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_1RD1RC_1LE0RB_0LG1LF_---1LE_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_18 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LD1LC_1RE0LB_1LG1RF_---1RE_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_1RD1RC_1LE0RB_1RG1LF_---1LE_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_19 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LD1LC_1RE0LB_1LG1RF_---1RE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_1RD1RC_1LE0RB_1RG1LF_---1LE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_20 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LF0RD_1LA0RE_0RA1RC_1LD0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RF0LD_1RA0LE_0LA1LC_1RD0RB_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6813_21 : ~halts (TM_from_str "1RB0RG_0LC1LF_0RD1LC_0LE1LB_0RA---_1LG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_0LD1RC_0RE1RB_0LA---_1RG1LF_1LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6813_22 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD---_1LE0LE_1RF1LD_0LB1LD_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD---_1RE0RE_1LF1RD_0RB1RD_0LD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6813_23 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD---_0LE1LF_0RA1LF_1LD0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD---_0RE1RF_0LA1RF_1RD0RE_0LF1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6813_24 : ~halts (TM_from_str "1RB0RG_0RC0RD_1RD---_0LE1RA_0LB1LF_1LE1LE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1LD---_0RE1LA_0RB1RF_1RE1RE_1RB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
