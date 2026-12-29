(* CTL7D_6773.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6773) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_00 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0RG_0LE0LE_1LA1LF_0LA---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0LG_0RE0RE_1RA1RF_0RA---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_01 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LB0RG_1LA1LA_0LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RB0LG_1RA1RA_0RA---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_02 : ~halts (TM_from_str "1RB0LF_0RC0LF_0RD---_1LE0RG_0LE0LF_1RA0LA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0LD---_1RE0LG_0RE0RF_1LA0RA_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LD_1RE0RG_1LF1RA_1RA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RD_1LE0LG_1RF1LA_1LA0RA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6773_04 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1LE_0LC0RB_1LA1RD_1LE0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD1RE_0RC0LB_1RA1LD_1RE0RG_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_05 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_0RE0LG_1RC0LC_0LA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LD_0LE0RG_1LC0RC_0RA0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6773_06 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD1RE_1LA0LA_1RF0LG_1LD0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD1LE_1RA0RA_1LF0RG_1RD0RG_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6773_07 : ~halts (TM_from_str "1RB0LF_0RC1LF_0LD---_0LE1LD_0RA1RC_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_0RD---_0RE1RD_0LA1LC_0LG1LF_1LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_08 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD1RG_1RE0RB_0LB---_0LB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1LD1LG_1LE0LB_0RB---_0RB1RF_0LC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_09 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD1RG_1RE0RB_1RF---_0LB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1LD1LG_1LE0LB_1LF---_0RB1RF_0LC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_10 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RF_0LE---_0LG1LA_0RC0RD_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LF_0RE---_0RG1RA_0LC0LD_0LA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RG_1RE0LC_0LA---_0LA1LF_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LG_1LE0RC_0RA---_0RA1RF_1LC1LG") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_12 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_0RF---_0LA0LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_0LF---_0RA0RG_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_13 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_0RF1RD_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_0LF1LD_0RA0RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_14 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_1LD0RF_0LA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_1RD0LF_0RA0LG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_15 : ~halts (TM_from_str "1RB0LF_1LB1LC_0RD0LA_0RE1RD_0RF0RA_1LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1RC_0LD0RA_0LE1LD_0LF0LA_1RG0RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6773_16 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RE0LD_0LB1RA_0RG1RF_0RC---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LE0RD_0RB1LA_0LG1LF_0LC---_0LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_17 : ~halts (TM_from_str "1RB0LF_1LC0LG_0LE1RD_0RD0RB_1LA1RD_0LA---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_0RE1LD_0LD0LB_1RA1LD_0RA---_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_18 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LF1LA_0RD1RE_0RB---_0LA1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RF1RA_0LD1LE_0LB---_0RA1RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6773_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0RE---_0RD1RC_1RG1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0LE---_0LD1LC_1LG1RG_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6773_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LD_1LA1RE_0RB0RG_1LC---_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RD_1RA1LE_0LB0LG_1RC---_0RE0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6773_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LD_1LA1RE_0RB0RG_1LC---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RD_1RA1LE_0LB0LG_1RC---_1RD0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_22 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RC1LA_1LE1RE_0RB---_0LA0RG_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LC1RA_1RE1LE_0LB---_0RA0LG_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_23 : ~halts (TM_from_str "1RB0LF_1LC1LE_0LD1LC_1RE---_1RA0RE_---1LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_0RD1RC_1LE---_1LA0LE_---1RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6773_24 : ~halts (TM_from_str "1RB0LF_1LC1LE_0LD1LC_1RE---_1RA0RE_0LG0RF_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_0RD1RC_1LE---_1LA0LE_0RG0LF_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
