(* CTL7D_7011.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7011) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_1RB0LG_0RF0RC_1LB1RF_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD0RC_1LB0RG_0LF0LC_1RB1LF_0LF0RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LF_1LE1RC_0RB1LF_1LA1RG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RF_1RE1LC_0LB1RF_1RA1LG_0LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LC_0LE0LF_1LF0LC_1RG0RG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RC_0RE0RF_1RF0RC_1LG0LG_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_03 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RC_1RE1RE_1LF1RG_0RG0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD0LC_1LE1LE_1RF1LG_0LG0RE_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_04 : ~halts (TM_from_str "1RB---_1LC1RE_0RE1LD_1LA0LD_1LF0RB_1RG0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE1RD_1RA0RD_1RF0LB_1LG0RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_05 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_0LE0RG_1RF0LE_1RA0LB_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RF0RD_0RE0LG_1LF0RE_1LA0RB_1RB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7011_06 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0LE_1LE0LD_0LA0LF_1LB1RG_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0RE_1RE0RD_0RA0RF_1RB1LG_0LG1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_07 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RF_0LD1LE_0LA0LB_0RF0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LF_0RD1RE_0RA0RB_0LF0LG_1RD1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7011_08 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RB_1RE0RC_1LF0RD_0LG0LE_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LB_1LE0LC_1RF0LD_0RG0RE_1RA1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_09 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RF_1LB0RC_0LG1LD_0RA1RD_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD1LF_1RB0LC_0RG1RD_0LA1LD_1LG0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_10 : ~halts (TM_from_str "1RB0LA_0RC0LD_0RD1RC_1LE0LA_1LF0LG_1LB0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_0LD1LC_1RE0RA_1RF0RG_1RB0LE_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7011_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1LA_0LD0LE_1RF---_0RF1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1RA_0RD0RE_1LF---_0LF1LG_1RC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7011_12 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LE0LD_0LC---_1RF1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RE0RD_0RC---_1LF1RA_0LF1LG_1RE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7011_13 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_0LC---_0RE1RF_1LG0LB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_0RC---_0LE1LF_1RG0RB_0RC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_14 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1LC_1RE1RA_1RF1RF_0LC1RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1RC_1LE1LA_1LF1LF_0RC1LG_0LF0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7011_15 : ~halts (TM_from_str "1RB0LA_1RC0LC_1LD0LE_1LF0LC_0LF1LA_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_1RD0RE_1RF0RC_0RF1RA_1LG---_0LG1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_16 : ~halts (TM_from_str "1RB0LA_1RC0RB_0LD0RD_---1LE_1LG1LF_0LE1LA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LB_0RD0LD_---1RE_1RG1RF_0RE1RA_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_17 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0RG_1LE0LD_1RF0RF_0LA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LC_1RD0LG_1RE0RD_1LF0LF_0RA0RC_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_18 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RC_0LE1RF_1RB1LA_0LE0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LC_0RE1LF_1LB1RA_0RE0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_19 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RD_0LA1RE_0RB0RF_0RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LD_0RA1LE_0LB0LF_0LG0LE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_20 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1RB_0LE0LG_1LA0LF_1LA1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD1LB_0RE0RG_1RA0RF_1RA1RC_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_21 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LF_0LE1RD_---0RA_1LG0LD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RF_0RE1LD_---0LA_1RG0RD_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_22 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0LA1LC_0RE1RF_0LA0RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0RA1RC_0LE1LF_0RA0LG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_23 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RB_0LA1LC_0RG0RF_0RB1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1LB_0RA1RC_0LG0LF_0LB1LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7011_24 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RF_1LA0LE_1RF1LF_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LF_1RA0RE_1LF1RF_0LA1LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
