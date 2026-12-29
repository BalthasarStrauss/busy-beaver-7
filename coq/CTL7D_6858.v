(* CTL7D_6858.v — 22 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6858) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_00 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LA1LD_1LA0LD_1LC0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RA1RD_1RA0RD_1RC0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6858_01 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LD1LC_1RE0RB_1RF0RD_0LC0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RD1RC_1LE0LB_1LF0LD_0RC0LA_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_02 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LD1LB_1LE0LE_0RF1LD_1LB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RD1RB_1RE0RE_0LF1RD_1RB1LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0LE_0LE1RF_1RA1LF_0RD0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0RE_0RE1LF_1LA1RF_0LD0RC_1RF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_04 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD0RE_1LE1LB_1RF1LC_---0LA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RA_0RD0LE_1RE1RB_1LF1RC_---0RA_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6858_05 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD0RF_1LE0LB_0LA0LD_1RB0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1LD0LF_1RE0RB_0RA0RD_1LB0LA_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6858_06 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD0RE_0LE0LC_0RF0LD_1RA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD0LE_0RE0RC_0LF0RD_1LA1RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6858_07 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1LG_1LB0LF_---0LD_1LC0LB_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1RG_1RB0RF_---0RD_1RC0RB_0LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_08 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0RD_0LD1LE_1LF0LE_1RG---_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0LD_0RD1RE_1RF0RE_1LG---_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6858_09 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LC_1RE---_0RE1LF_1RA0LF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RC_1LE---_0LE1RF_1LA0RF_1RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1RE0LE_1RF1RC_0RG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1LE0RE_1LF1LC_0LG0RD_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_---0LD_0RE0LB_1LF1LE_1RA0LE_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---0RD_0LE0RB_1RF1RE_1LA0RE_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6858_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1LB0RA_0RB---_1RG1RB_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_1RB0LA_0LB---_1LG1LB_0LD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_13 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LF0LD_1LE0LB_0LB0RA_1LG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_0RF0RD_1RE0RB_0RB0LA_1RG---_1LA0LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6858_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LE0LD_1LC1LD_0RF1RG_---1LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RE0RD_1RC1RD_0LF1LG_---1RG_0LA1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_15 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_1LC0LE_0RF0LD_1RA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0RD_1RC0RE_0LF0RD_1LA0LC_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_16 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE1LD_0LE0LB_0RA1LC_0RC1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE1RD_0RE0RB_0LA1RC_0LC1LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE1RD_0RB0LC_0RC0LF_1LD0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE1LD_0LB0RC_0LC0RF_1RD0LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_18 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RD_1RA1LE_---1LB_1LA1LC_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD1LD_1LA1RE_---1RB_1RA1RC_0LB0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_19 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD1LF_1LA1RD_1LB0LC_1LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD1RF_1RA1LD_1RB0RC_1RG0RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6858_20 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LA_1RF0LB_0LD0RC_1RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0RA_1LF0RB_0RD0LC_1LA0LE_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6858_21 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD1LE_1LC1RA_1LA1LC_---0LA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD1RE_1RC1LA_1RA1RC_---0RA_0LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
