(* CTL7D_1865.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1865) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_00 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD1LE_0LE1LC_0LA0RF_1LD0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RD1RE_0RE1RC_0RA0LF_1RD0LG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_01 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_1RB1LC_1RF0RB_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_1LB1RC_1LF0LB_0LA0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_02 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_1RB1LC_1RF0RB_1LF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_1LB1RC_1LF0LB_1RF1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1865_03 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD1RE_1LA1LD_0RF1RG_1RD0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD1LE_1RA1RD_0LF1LG_1LD0RD_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1865_04 : ~halts (TM_from_str "1RB0LC_0LC1LE_1RD1LC_1RE1LA_1RG1RF_0LB0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RE_1LD1RC_1LE1RA_1LG1LF_0RB0LA_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_05 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_1LE0RE_0LA0LB_0LA0RG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_1RE0LE_0RA0RB_0RA0LG_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_06 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF1RD_1LG0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF1LD_1RG0RD_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_07 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_1LE0RF_0LA0LE_0RE0RG_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RF_1RE0LF_0RA0RE_0LE0LG_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_08 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LG_0LE1RA_---0LF_1LG1LF_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1RG_0RE1LA_---0RF_1RG1RF_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_09 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA1RB_0RE1RA_0LG---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA1LB_0LE1LA_0RG---_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_10 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RG_0LE---_0RA0LF_0LG0RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1LG_0RE---_0LA0RF_0RG0LC_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LE_0RD1RE_1RF1LA_1LG0RA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RE_0LD1LE_1LF1RA_1RG0LA_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1865_12 : ~halts (TM_from_str "1RB0LC_1LA0LC_1LD0RF_1RE0LE_1LB1RA_1RG---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RC_1RD0LF_1LE0RE_1RB1LA_1LG---_0LD1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_13 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD0LG_1LE0LC_0RF1RE_1LB1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_1RD0RG_1RE0RC_0LF1LE_1RB1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_14 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RF_0LE0RA_1LB1LC_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD0LF_0RE0LA_1RB1RC_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_15 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB0LE_---1RE_1RF1LA_1LG1LB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB0RE_---1LE_1LF1RA_1RG1RB_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1865_16 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB---_0RG0RE_1RF1RD_1LB1RF_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB---_0LG0LE_1LF1LD_1RB1LF_1RG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_17 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LA_0RE1LC_1RF1RG_0RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD0RA_0LE1RC_1LF1LG_0LA0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_18 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD0LG_0LE1LB_1RF1LE_1LD0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD0RG_0RE1RB_1LF1RE_1RD0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_1LA0RA_1RF0LB_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RC_1RA0LA_1LF0RB_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB0RG_0RF0RC_1RD1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB0LG_0LF0LC_1LD1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1865_21 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0RE_0LE1LC_1LF0LD_1RB0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0LE_0RE1RC_1RF0RD_1LB0RG_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_22 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RD0LG_1RF0RE_---0RC_1RA0RF_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LD0RG_1LF0LE_---0LC_1LA0LF_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_23 : ~halts (TM_from_str "1RB0LC_1LB1RC_1LE0RD_1LA1RA_---1LF_0LA1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_1RE0LD_1RA1LA_---1RF_0RA1RG_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1865_24 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_1LE1RE_1RF1LB_0RG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RA1RD_1RE1LE_1LF1RB_0LG0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
