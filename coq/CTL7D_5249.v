(* CTL7D_5249.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5249) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5249_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LC_0RF0LE_1RD0RD_1LB0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0RC_0LF0RE_1LD0LD_1RB0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5249_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RE_0LA1LD_1RF0RC_0RE0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LE_0RA1RD_1LF0LC_0LE0LB_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_02 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD1RE_0LA1LD_---0RF_1LA1RF_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_0RD1LE_0RA1RD_---0LF_1RA1LF_1LF0LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5249_03 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA1RC_1LF0RE_1RD1RC_0LA0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA1LC_1RF0LE_1LD1LC_0RA0RB_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5249_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RB_0LE1LF_1LA0LB_0LG---_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0LD0LB_0RE1RF_1RA0RB_0RG---_1LE1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5249_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_0LC1LC_0RA0LD_0LD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LF_0RC1RC_0LA0RD_0RD0LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_06 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RD1RC_1LB1RF_1RB0LB_0RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RE_1LD1LC_1RB1LF_1LB0RB_0LF1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_07 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LA1RD_0RE---_1RF0LG_1RC1RA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1RA1LD_0LE---_1LF0RG_1LC1LA_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_08 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RF_1LE1RD_0LA1RG_1RG0RA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD1LF_1RE1LD_0RA1LG_1LG0LA_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA---_1LC1RF_0RD0LB_1RG0RE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA---_1RC1LF_0LD0RB_1LG0LE_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RA_0RE1LF_1LG1RC_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LA_0LE1RF_1RG1LC_1RG---_0RA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_11 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RF_1LE0RD_0LA0LF_1LG1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LF_1RE0LD_0RA0RF_1RG1LA_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5249_12 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RA1LD_0RA0LD_1LF---_0RG0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LA1RD_0LA0RD_1RF---_0LG0RG_0RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5249_13 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RA1LD_0RA0LD_1LF---_1RC0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LA1RD_0LA0RD_1RF---_1LC0RG_0RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_14 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_0RA0LA_0LF---_0RC1LD_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LA1RD_0LA0RA_0RF---_0LC1RD_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5249_15 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_0RE0LA_1LF0LF_1RC0LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LG_0LE0RA_1RF0RF_1LC0RD_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RG_1LE1RA_0LF0RA_1LA0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LG_1RE1LA_0RF0LA_1RA0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_17 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD1RA_1RF1LA_1LD1LE_0RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD1LA_1LF1RA_1RD1RE_0LG1LB_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_18 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LA_1LA1LF_1LC1LE_0RC1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RA_1RA1RF_1RC1RE_0LC1LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5249_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LB_0LA---_1RF0LA_1LG0LG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RB_0RA---_1LF0RA_1RG0RG_0LE1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_20 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0LF_0RF1LA_0LD0LA_1RB1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD0RF_0LF1RA_0RD0RA_1LB1LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_21 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD1RF_1RE0LA_0LB0LA_0RF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD1LF_1LE0RA_0RB0RA_0LF1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5249_22 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD---_0RE1RG_1LF0RG_0LG1LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD---_0LE1LG_1RF0LG_0RG1RE_0LA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_23 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_1LC---_0RG0LC_0LB0RB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1RD_1RC---_0LG0RC_0RB0LB_0LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5249_24 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RE0RD_1RC0LD_1LA0RG_1RA1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_1LE0LD_1LC0RD_1RA0LG_1LA1RA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
