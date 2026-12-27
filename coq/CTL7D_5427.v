(* CTL7D_5427.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5427) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_00 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_0RF1LC_1LD0LB_---1RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RE_0LF1RC_1RD0RB_---1LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5427_01 : ~halts (TM_from_str "1RB0RG_0LC0RD_---0LD_0LE1LD_1RF0LG_1RA1RC_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_---0RD_0RE1RD_1LF0RG_1LA1LC_1LE1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5427_02 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RD0LB_1RA1LF_1LC0RD_0LA---_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1LD0RB_1LA1RF_1RC0LD_0RA---_0LE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0RA_1RE---_1LF0RD_1LG0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD0LA_1LE---_1RF0LD_1RG0RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_04 : ~halts (TM_from_str "1RB0RG_0RC1RB_0RD1LG_1LE1RA_0LF---_1LC1LD_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_0LD1RG_1RE1LA_0RF---_1RC1RD_1RF0RB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5427_05 : ~halts (TM_from_str "1RB0RG_1LC---_1LC1LD_1LE1RG_1LF1RA_1RE0LB_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RC1RD_1RE1LG_1RF1LA_1LE0RB_1RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_---0LD_1LE0LF_0RF0LB_1LD0LG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_---0RD_1RE0RF_0LF0RB_1RD0RG_1LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5427_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_0RE1LB_1LF1LD_1RB---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RB_0LE1RB_1RF1RD_1LB---_1LE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5427_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_---0LD_1LE1RF_1LA1LG_1RD1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---0RD_1RE1LF_1RA1RG_1LD1LA_1RG0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_09 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RB1LC_1LE0LC_0RF0LC_0RA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0LB1RC_1RE0RC_0LF0RC_0LA1LF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LF0LD_0RA0LE_1RD0RB_0LD1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RF0RD_0LA0RE_1LD0LB_0RD1LF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_11 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RF0LD_0RE1LD_1LB0LD_0RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0LF0RD_0LE1RD_1RB0RD_0LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_12 : ~halts (TM_from_str "1RB1LA_0RC0LG_0RD0RG_1RE1LF_1RF---_0LD1LC_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_0LD0LG_1LE1RF_1LF---_0RD1RC_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_13 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RE_0LE0RG_0RA1LF_0LD1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0LE_0RE0LG_0LA1RF_0RD1RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_14 : ~halts (TM_from_str "1RB1LA_1LA0LC_---1LD_0RE1LB_0RF1RE_1LG0RG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_---1RD_0LE1RB_0LF1LE_1RG0LG_1RD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_15 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LA1RD_1RG1RE_1RC1LB_0RB1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1RA1LD_1LG1LE_1LC1RB_0LB1RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_16 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_1LC0RG_1RF0LC_0RA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RE0RD_1RC0LG_1LF0RC_0LA0LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_17 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD1LE_1LA1RF_1RD1LB_1RG1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD1RE_1RA1LF_1LD1RB_1LG1LE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5427_18 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RE_1RE---_1RF1LB_1RG0LB_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LE_1LE---_1LF1RB_1LG0RB_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_19 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0RF_1LG0LE_1RB1LD_0LA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA0LF_1RG0RE_1LB1RD_0RA0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5427_20 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD0RE_---1RE_1LG1LF_0LG0RC_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD0LE_---1LE_1RG1RF_0RG0LC_0RA0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5427_21 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RC_1LE1RD_1RF0LA_1RC0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD0LC_1RE1LD_1LF0RA_1LC0RE_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_22 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD1LB_1RE0LE_1LA1RF_1RC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LD_1LD1RB_1LE0RE_1RA1LF_1LC0LG_0RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5427_23 : ~halts (TM_from_str "1RB1LB_0RC0RB_0RD0LF_1RE1LE_1LA---_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_0LD0RF_1LE1RE_1RA---_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5427_24 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_0LB---_1LF1RF_1LB0RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LE_0RB---_1RF1LF_1RB0LG_0LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
