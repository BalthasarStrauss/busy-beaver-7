(* CTL7D_1513.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1513) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0LF_0RG1LA_1LB0RB_---1LD_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD0RF_0LG1RA_1RB0LB_---1RD_1LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_0RA1LD_1LB1LE_1RB0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LF_0LA1RD_1RB1RE_1LB0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_02 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD1RE_1RE---_1LF0RC_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD1LE_1LE---_1RF0LC_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_03 : ~halts (TM_from_str "1RB0LF_0LC---_1RC1LD_1RE1LD_0RG1LA_1RE0LE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1LC1RD_1LE1RD_0LG1RA_1LE0RE_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_04 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0RD_1LC0LE_0RG1LA_0RB0LE_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1LE0LD_1RC0RE_0LG1RA_0LB0RE_1RD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_05 : ~halts (TM_from_str "1RB0LF_0LC0RC_0LG1RD_1LC1RE_1LA0RE_0LA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_0RG1LD_1RC1LE_1RA0LE_0RA0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1513_06 : ~halts (TM_from_str "1RB0LF_0LC0RG_---1LD_1LE0LA_1RA1LB_1RG1LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_---1RD_1RE0RA_1LA1RB_1LG1RA_1RF1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_07 : ~halts (TM_from_str "1RB0LF_0LC1LF_1RE1RD_0RC---_1LF0RG_1RB0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_1LE1LD_0LC---_1RF0LG_1LB0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_08 : ~halts (TM_from_str "1RB0LF_0LC1RG_---1LD_1LE1LD_1LF0RF_1RB1LA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_---1RD_1RE1RD_1RF0LF_1LB1RA_0LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_09 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE1RA_1LG0LA_1LE0RE_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE1LA_1RG0RA_1RE0LE_1LG1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_10 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LD_0RE1LA_1LF0RG_1RG1RG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RD_0LE1RA_1RF0LG_1LG1LG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1513_11 : ~halts (TM_from_str "1RB0LF_0RC0LA_0LD1RA_1RE1RG_1LA0RD_1RB1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0RD1LA_1LE1LG_1RA0LD_1LB1RD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1513_12 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD0RD_1RE1RG_1LA1RF_1LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1LD0LD_1LE1LG_1RA1LF_1RA0RE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD1RG_1RE1LF_1LD---_1LA0LG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD1LG_1LE1RF_1RD---_1RA0RG_0RB1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RA_0LE0LE_1LB1LF_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LA_0RE0RE_1RB1RF_1RA1RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_15 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD1RG_1RE0LB_0LA0RA_1LA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD1LG_1LE0RB_0RA0LA_1RA1RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_16 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LG_1RE1LA_1LF1RE_1LC1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RG_1LE1RA_1RF1LE_1RC1RD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_17 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_1LE0RE_0LF0LF_1RA0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_1RE0LE_0RF0RF_1LA0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_18 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD---_1LA1RG_0LD1RA_1RA1LD_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD---_1RA1LG_0RD1LA_1LA1RD_1LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_19 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RB_0RE1LC_1LF---_1LA0LA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1LB_0LE1RC_1RF---_1RA0RA_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_20 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RA_1LC1LE_0LF1RF_1LG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0LD0LA_1RC1RE_0RF1LF_1RG---_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_21 : ~halts (TM_from_str "1RB0LF_0RC1LC_1LD0RD_1LE0LA_1RA1LD_1LG1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_1RD0LD_1RE0RA_1LA1RD_1RG1LF_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_22 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LB0LD_0RE0RC_1RF0RA_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RB0RD_0LE0LC_1LF0LA_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_23 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE---_1LG1RA_1RE1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE---_1RG1LA_1LE1RC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1513_24 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LC0RD_0LE0RA_1LA1LA_1LG1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RC0LD_0RE0LA_1RA1RA_1RG1LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
