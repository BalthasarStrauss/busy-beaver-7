(* CTL7D_6916.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6916) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_00 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_1RE0RF_1RG1RD_1RE0LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_1LE0LF_1LG1LD_1LE0RB_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_01 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RF0RD_1LC1LE_1LB0RD_---1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_0LF0LD_1RC1RE_1RB0LD_---1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6916_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1LE0RA_1RA0LF_0LC0LG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---0RD_1RE0LA_1LA0RF_0RC0RG_1LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6916_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LF1LD_0RE0LG_1LB0RB_1RA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RF1RD_0LE0RG_1RB0LB_1LA0RD_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6916_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1RE0LF_1RC1LD_1LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1LA0RD_1LE0RF_1LC1RD_1RG0RB_---0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_05 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RA1RE_0RA1RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LA1LE_0LA1LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6916_06 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RD1LD_1RA0LC_1RF1LD_---0RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LD1RD_1LA0RC_1LF1RD_---0LG_1RB0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC1LA_0RD0RB_---0LF_---1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC1RA_0LD0LB_---0RF_---1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC1LA_0RD0RB_1LA0LF_---1LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC1RA_0LD0LB_1RA0RF_---1RG_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC1LA_0RD0RB_1RB0LF_---1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC1RA_0LD0LB_1LB0RF_---1RG_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RB0LD_1RA0LA_0RF1RG_0RC1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LB0RD_1LA0RA_0LF1LG_0LC1LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_11 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LF0LD_0LE1LB_0RF0LB_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RF0RD_0RE1RB_0LF0RB_1LG---_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6916_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LE0LD_1LC1LD_0RA1RB_0RG1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RE0RD_1RC1RD_0LA1LB_0LG1LE_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6916_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LE0LD_1LC1LD_0RA1RB_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RE0RD_1RC1RD_0LA1LB_0LG1LE_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6916_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE0LD_1LC1LD_0RA1RB_0RG1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LE0RD_1RC1RD_0LA1LB_0LG1LE_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_15 : ~halts (TM_from_str "1RB1RE_1RC0LB_1RD1LA_0RE1RF_1LE1LC_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_1LD1RA_0LE1LF_1RE1RC_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_16 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0LG_1LF0RA_0RC1RD_1LA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0RG_1RF0LA_0LC1LD_1RA0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_17 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD1RB_0LA1LC_0LG0RF_0RB1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1RD1LB_0RA1RC_0RG0LF_0LB1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_18 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LE1RD_1RE---_1LF0RG_1RA0LB_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_0RE1LD_1LE---_1RF0LG_1LA0RB_0LF0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_19 : ~halts (TM_from_str "1RB1RF_0RC0LC_0LD0RD_1LE0LG_0RA1LC_1RB0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_0RD0LD_1RE0RG_0LA1RC_1LB0RC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6916_20 : ~halts (TM_from_str "1RB1RF_0RC1LC_0RD0RE_1LD0LE_0LF1RC_1RG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RC_0LD0LE_1RD0RE_0RF1LC_1LG1RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6916_21 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RD1LA_1RF1RE_0RD---_0RG0RC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LD1RA_1LF1LE_0LD---_0LG0LC_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_22 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RE0RD_0RG1LB_0RA1RA_1LD0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LE0LD_0LG1RB_0LA1LA_1RD0LC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6916_23 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RE0RD_1RG1LB_0RA1RA_1LD0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LE0LD_1LG1RB_0LA1LA_1RD0LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6916_24 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD0LD_1RA0LC_0RC0RC_0RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD0RD_1LA0RC_0LC0LC_0LD1LG_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
