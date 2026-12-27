(* CTL7D_5340.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5340) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD0RD_1LE0RE_1RA0LB_1LD1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD0LD_1RE0LE_1LA0RB_1RD1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_01 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1LE0LF_0LF0LA_0LB1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA0RD_1RE0RF_0RF0RA_0RB1RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_02 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RB1LC_1RF0RG_0LC1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LB1RC_1LF0LG_0RC1LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_03 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RE1LC_1RF0RG_0LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LE1RC_1LF0LG_0RG1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_04 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LD1RA_1LE1LC_0RF---_1RB1RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_0RD1LA_1RE1RC_0LF---_1LB1LG_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5340_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE0LD_1RA0LA_0RB0LF_1LB1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE0RD_1LA0RA_0LB0RF_1RB1RG_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5340_06 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD---_1RF1LE_1LD0RD_0RA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD---_1LF1RE_1RD0LD_0LA0RG_1LD0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_07 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LA1LE_1LE1RF_1RF0LC_---1RG_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LD_1RA1RE_1RE1LF_1LF0RC_---1LG_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_08 : ~halts (TM_from_str "1RB0RC_0LC0LC_---1RD_1LE1RA_1LG1LF_1RG0LD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RC_---1LD_1RE1LA_1RG1RF_1LG0RD_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_09 : ~halts (TM_from_str "1RB0RC_0LC1LE_---1RD_1LE0LE_1LF1LE_0RG0LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RE_---1LD_1RE0RE_1RF1RE_0LG0RE_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_10 : ~halts (TM_from_str "1RB0RC_0RC0LB_1RD---_0RE1RA_1RF0RA_1LG1RD_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_1LD---_0LE1LA_1LF0LA_1RG1LD_0RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5340_11 : ~halts (TM_from_str "1RB0RC_0RC0LC_1LD1RA_1RE1LE_0RG0RF_1RC0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1RD1LA_1LE1RE_0LG0LF_1LC0LD_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_12 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD1RG_1LD1RE_1LF1LE_1RB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD1LG_1RD1LE_1RF1RE_1LB0RE_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5340_13 : ~halts (TM_from_str "1RB0RC_1LC0LC_1LD1RA_1RE1LE_0RG0RF_1RC0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1RD1LA_1LE1RE_0LG0LF_1LC0LD_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_14 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE0LD_1LC0LE_1LD0RF_1RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LE0RD_1RC0RE_1RD0LF_1LA1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5340_15 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LA1LD_0LB1LE_0LF0RB_---1LG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RA1RD_0RB1RE_0RF0LB_---1RG_0LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_16 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0LG_1LE0LE_0RF0LC_0LD1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0RG_1RE0RE_0LF0RC_0RD1LG_1LA1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_17 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RC1RD_1LE1RF_1LG0LB_1RA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_1LC1LD_1RE1LF_1RG0RB_1LA1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_18 : ~halts (TM_from_str "1RB0RD_1LB0RC_0LD1LC_1LE---_1LF0LE_0RG0RB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0LC_0RD1RC_1RE---_1RF0RE_0LG0LB_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_19 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_1RE1RC_1LE1LF_1LG1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_1LE1LC_1RE1RF_1RG1RF_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_20 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE1LD_0LC0LB_0RA0RF_1RE0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE1RD_0RC0RB_0LA0LF_1LE0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_21 : ~halts (TM_from_str "1RB0RD_1LC1LD_---1LA_1RF1RE_0LF0LB_1LE0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_---1RA_1LF1LE_0RF0RB_1RE0LG_1LF1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_22 : ~halts (TM_from_str "1RB0RD_1LC1RB_---1RA_1RE1RC_1LE1RF_1LG1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_---1LA_1LE1LC_1RE1LF_1RG1RF_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_23 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE1LD_0LC0LB_0RA0RF_1RE0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LE1RD_0RC0RB_0LA0LF_1LE0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5340_24 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA1RF_0RC1LE_0LC0LG_0RE1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA1LF_0LC1RE_0RC0RG_0LE1LC_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
