(* CTL7D_6746.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6746) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_00 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LD0LA_1RE0LC_0RF0RD_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RD0RA_1LE0RC_0LF0LD_0LA0LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LA_1RE0LC_0RF0RD_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RA_1LE0RC_0LF0LD_0LA0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_02 : ~halts (TM_from_str "1RB1LC_0LC1RF_0LE1LD_0RA1RE_1LA0LG_0RD1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_0RE1RD_0LA1LE_1RA0RG_0LD1LC_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_03 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD0LC_1LE0LA_1LA0LE_0RF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LD0RC_1RE0RA_1RA0RE_0LF0LG_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_04 : ~halts (TM_from_str "1RB1LC_0RC0LC_0LD0RE_1LA0LG_1RF0LG_1RB0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RC_0RD0LE_1RA0RG_1LF0RG_1LB0RC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RG_1RE0LC_1RF0RE_1LD0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LG_1LE0RC_1LF0LE_1RD0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_06 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RD_1LA0LG_0LF0RE_1RE1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0LD_1RA0RG_0RF0LE_1LE1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_07 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RD_1LA0LG_1RA0RF_0LE0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0LD_1RA0RG_1LA0LF_0RE0LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6746_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LC_1LE---_0RE0RF_1RA0LG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RC_1RE---_0LE0LF_1LA0RG_1LG0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6746_09 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LD_1LA1RD_0LC0RF_0RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RD_1RA1LD_0RC0LF_0LG0RF_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6746_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LC_1LB1RC_---1RF_0RG0RA_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD0RC_1RB1LC_---1LF_0LG0LA_0RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_11 : ~halts (TM_from_str "1RB1LC_1LB0LC_1RD1RE_1LC0RF_0RD1RA_0RB0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_1LD1LE_1RC0LF_0LD1LA_0LB0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6746_12 : ~halts (TM_from_str "1RB1LC_1LB1RA_---0LD_1LE0RF_1RF0LE_1LG0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LA_---0RD_1RE0LF_1LF0RE_1RG0LD_1LA0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6746_13 : ~halts (TM_from_str "1RB1LC_1LC---_---0LD_1LE0RF_1RF0LE_1LG0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_---0RD_1RE0LF_1LF0RE_1RG0LD_1LA0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_14 : ~halts (TM_from_str "1RB1LC_1LC0LA_---0LD_1LE0RG_1RF0LE_1LB0RD_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_---0RD_1RE0LG_1LF0RE_1RB0LD_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_15 : ~halts (TM_from_str "1RB1LC_1LC1LG_---0LD_1LE0LA_0RF1RF_1LA1RE_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_---0RD_1RE0RA_0LF1LF_1RA1LE_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_16 : ~halts (TM_from_str "1RB1LC_1LC1LG_---0LD_1RE0LA_0RF1RF_1LA1RE_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_---0RD_1LE0RA_0LF1LF_1RA1LE_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_17 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD0RF_1LD0LE_1RA1RE_---0RG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD0LF_1RD0RE_1LA1LE_---0LG_0LD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_18 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LA1LA_---1RE_1RF1RE_0RG0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_0RA1RA_---1LE_1LF1LE_0LG0RC_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_19 : ~halts (TM_from_str "1RB1LD_0LC0RG_1RD1LC_---0RE_0RF0LB_1LF1LA_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1LD1RC_---0LE_0LF0RB_1RF1RA_1RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_20 : ~halts (TM_from_str "1RB1LD_0LC1RE_0LA0RD_1LA1LB_1LE0RF_---1RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_0RA0LD_1RA1RB_1RE0LF_---1LG_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_21 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RD1LC_---0RE_0RF0LB_1LF1LA_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1LD1RC_---0LE_0LF0RB_1RF1RA_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_22 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0RC_1LA0RB_0LF0LA_---0RG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0LC_1RA0LB_0RF0RA_---0LG_1RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6746_23 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0RC_1LA0RB_1LF0LA_---1LG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0LC_1RA0LB_1RF0RA_---1RG_1RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6746_24 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_1RE1RG_1RA0RF_---0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_1LE1LG_1LA0LF_---0LD_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
