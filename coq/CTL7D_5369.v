(* CTL7D_5369.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5369) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_00 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RF_1RE0RE_1LF1LG_0RB1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LF_1LE0LE_1RF1RG_0LB1RA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5369_01 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1LE1LD_1RF0LD_1RA0RG_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1RE1RD_1LF0RD_1LA0LG_0RF0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_02 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RC_0LE1LA_0RF1LG_1LD0LF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0LC_0RE1RA_0LF1RG_1RD0RF_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_03 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0RE_1LE1RG_0RG0LF_1RE0LE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0LE_1RE1LG_0LG0RF_1LE0RE_0RC1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_04 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RE_0LE1LD_1RA0RG_0RG0RD_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD1LE_0RE1RD_1LA0LG_0LG0LD_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_1RE0LC_0RA1RG_1RC1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RD_1LE0RC_0LA1LG_1LC1LD_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_06 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RB_1LF0RE_1RD0RA_1LG0LD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LB_1RF0LE_1LD0LA_1RG0RD_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5369_07 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1LG_0LF0LE_1LD1LD_1RA0LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1RG_0RF0RE_1RD1RD_1LA0RF_0LF0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5369_08 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1LG_1RB0LE_1LD1LD_1RA0LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1RG_1LB0RE_1RD1RD_1LA0RF_0LF0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5369_09 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1LG_1RB0LE_1RE1LD_1RA0LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1RG_1LB0RE_1LE1RD_1LA0RF_0LF0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_10 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_0LF0LC_0RB0LF_1RA1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LE_0RF0RC_0LB0RF_1LA1RG_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_11 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_0LE1RE_1RA1LF_0LA0LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LG_0RE1LE_1LA1RF_0RA0RC_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_12 : ~halts (TM_from_str "1RB0LA_0RC1RD_1RD0RG_0LE0LF_0RA1LD_1LE0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1LD0LG_0RE0RF_0LA1RD_1RE0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5369_13 : ~halts (TM_from_str "1RB0LA_1LC---_1LD1LC_0LE0RC_1RF0RG_1RG0LG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RD1RC_0RE0LC_1LF0LG_1LG0RG_1LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5369_14 : ~halts (TM_from_str "1RB0LA_1LC---_1LD1LC_0LE1LD_1RF0RG_1RG0LG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RD1RC_0RE1RD_1LF0LG_1LG0RG_1LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5369_15 : ~halts (TM_from_str "1RB0LA_1LC---_1RE0LD_1LE0LG_1RF1RF_1LA0RE_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1LE0RD_1RE0RG_1LF1LF_1RA0LE_0LC1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5369_16 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RF0LD_0RE0LB_1RC0LD_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LF0RD_0LE0RB_1LC0RD_1LA0LG_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_17 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1LE0LD_0LF0RE_1RB1RC_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1RE0RD_0RF0LE_1LB1LC_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_18 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD0LC_1RE1RA_1LF0RF_1RC0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD0RC_1LE1LA_1RF0LF_1LC0RG_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5369_19 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RB_0RA0LE_0RD0LF_1LE0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LB_0LA0RE_0LD0RF_1RE0RB_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_20 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RF1LD_1RB0LG_1LA0RC_1RA0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1LF1RD_1LB0RG_1RA0LC_1LA0LE_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5369_21 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RE_1LA1RE_1RF---_0LG0RG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD0LE_1RA1LE_1LF---_0RG0LG_0RA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5369_22 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD---_1LD1LA_1RA1RF_1RG1RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0RD---_1RD1RA_1LA1LF_1LG1LB_0RG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5369_23 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD1LG_1LD1LA_1RA1RF_1RC1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0RD1RG_1RD1RA_1LA1LF_1LC1LB_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5369_24 : ~halts (TM_from_str "1RB0LB_0RC1RB_0RD1RG_1LE1LD_0RF0LF_1RB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_0LD1LG_1RE1RD_0LF0RF_1LB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
