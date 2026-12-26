(* CTL7D_1185.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1185) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_00 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RB_1LE---_0LA0LB_0LA0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD1LB_1RE---_0RA0RB_0RA0LG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_01 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD0LA_1LE0RC_1LB0RA_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD0RA_1RE0LC_1RB0LA_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_02 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD0LA_1RE0RB_0LA0LA_1LB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD0RA_1LE0LB_0RA0RA_1RB1RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1185_03 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD0RA_1RE0LD_1LB1RG_0LB1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD0LA_1LE0RD_1RB1LG_0RB1RC_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1185_04 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD0RG_1RE1LE_1LA0RB_1RA1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD0LG_1LE1RE_1RA0LB_1LA1RD_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_05 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1LB_1LB1RG_0LB0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD1LA_1LE1RB_1RB1LG_0RB0RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_06 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1RA_1LB1RG_0LB0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD1LA_1LE1LA_1RB1LG_0RB0RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_07 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD0RA_1LE1RF_1LB0LB_0RD0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD0LA_1RE1LF_1RB0RB_0LD0LE_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_08 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD1RA_1RE---_0LA1LG_1LE0LA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD1LA_1LE---_0RA1RG_1RE0RA_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD1RA_1RE---_0LA1LG_1RE0RG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD1LA_1LE---_0RA1RG_1LE0LG_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_10 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD---_1RE1LB_1LA0LF_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD---_1LE1RB_1RA0RF_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_11 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD---_1RE1LB_1LA0LF_1RD0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD---_1LE1RB_1RA0RF_1LD0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0LA_1LE0RC_1RA1LE_---1LB_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD0RA_1RE0LC_1LA1RE_---1RB_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1185_13 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RF_1LE0RD_0LF1LB_0LA1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD0LF_1RE0LD_0RF1RB_0RA1RD_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_14 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1RA_0LE---_0RC1LF_1LG0LA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1LA_0RE---_0LC1RF_1RG0RA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_15 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1RG_1LE1RE_1RC0RA_1LA1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1LG_1RE1LE_1LC0LA_1RA1RE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_16 : ~halts (TM_from_str "1RB1LF_0RC0RA_0LD0LE_1LE---_1RA1LA_0LC1LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_0RD0RE_1RE---_1LA1RA_0RC1RG_1LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_17 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD---_1LE1RG_0LF0LE_1RF1LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD---_1RE1LG_0RF0RE_1LF1RD_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1185_18 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0LC_1LE0LA_1RB0LD_0LG0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0RC_1RE0RA_1LB0RD_0RG0LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1185_19 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0LD_0LE0LG_1LA1LC_1RE---_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0RD_0RE0RG_1RA1RC_1LE---_0LE0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_20 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0RF_1LE0LE_0LA0LD_0RG1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0LF_1RE0RE_0RA0RD_0LG1RA_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_21 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0RF_1LE0LE_0LA0LD_0RG1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0LF_1RE0RE_0RA0RD_0LG1RF_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_22 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1LE0RA_1LA0LE_1RE0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1RE0LA_1RA0RE_1LE0RG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_23 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1LE0RA_1LA0LE_1RE1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1RE0LA_1RA0RE_1LE1RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1185_24 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_0RE1RA_0LG1RG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0RA_1RE---_0LE1LA_0RG1LG_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
