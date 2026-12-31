(* CTL7D_6954.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6954) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_00 : ~halts (TM_from_str "1RB---_0LC1RD_1LA0LB_0RE0LE_1RF1RG_1LD0LB_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RA0RB_0LE0RE_1LF1LG_1RD0RB_1RF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LE_0LE0LD_1RG1RF_1LD0RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RE_0RE0RD_1LG1LF_1RD0LA_0LE0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_0LF0LE_1RG1RD_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_0RF0RE_1LG1LD_0LF0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_03 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1RB0LF_0LF1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1LB0RF_0RF1RG_0RE0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6954_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_1LE0LB_1RB0RD_0RG0LC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_1RE0RB_1LB0LD_0LG0RC_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6954_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LB_1LE0LB_1RF0RD_1RD0RA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RB_1RE0RB_1LF0LD_1LD0LA_0LF1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_0LD1RE_0LF1LE_1LA0RB_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_0RD1LE_0RF1RE_1RA0LB_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6954_07 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RC_1LB0LD_0RF0LE_0LG1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LC_1RB0RD_0LF0RE_0RG1LG_1LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_08 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RA_0RE1RE_1RF1RD_1LG1LB_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LA_0LE1LE_1LF1LD_1RG1RB_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_09 : ~halts (TM_from_str "1RB0LA_0LC0LE_0RB0LD_1RE---_0RF1LA_1RG0RG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_0LB0RD_1LE---_0LF1RA_1LG0LG_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6954_10 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA0RF_0RG1RD_1LF1RD_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LE_1RA0LF_0LG1LD_1RF1LD_0LA1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6954_11 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_1RA1RE_1RF1RA_0LA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1RA_1LA1LE_1LF1LA_0RA0LG_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6954_12 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE1LG_0RE1RF_1LD0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE1RG_0LE1LF_1RD0RB_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_13 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LC0RD_1LA1LE_0LF1RD_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RC0LD_1RA1RE_0RF1LD_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_14 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LG1LD_1RE---_0LG1RF_1LF0RE_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RG1RD_1LE---_0RG1LF_1RF0LE_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_15 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RG1LD_1RE---_0LC1RF_1LF0RE_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LG1RD_1LE---_0RC1LF_1RF0LE_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6954_16 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LG0LD_1LA---_0RE1RF_1LF0LC_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RG0RD_1RA---_0LE1LF_1RF0RC_0LF0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_17 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LA0LD_1RE---_0RE1RF_0LG0LC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RA0RD_1LE---_0LE1LF_0RG0RC_0LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_18 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE0RB_0RB1RC_1RA1LF_1LG1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE0LB_0LB1LC_1LA1RF_1RG1RG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_19 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RD1LD_0LE0RA_1RA1LD_1RE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LD1RD_0RE0LA_1LA1RD_1LE1LG_1RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_20 : ~halts (TM_from_str "1RB0LC_0LA1LC_1LD1LF_1RE---_1RA0RE_0LG1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RC_1RD1RF_1LE---_1LA0LE_0RG1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6954_21 : ~halts (TM_from_str "1RB0LC_0LC0RA_0LB1LD_1RE0LF_0LA1RA_---1LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_0RB1RD_1LE0RF_0RA1LA_---1RG_1RE0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_22 : ~halts (TM_from_str "1RB0LC_0RC1LF_0LD0RD_1LE0LG_0RF0LE_1LC1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0RD0LD_1RE0RG_0LF0RE_1RC1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_23 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RD0RA_0RE1RD_0RF0RG_0RB0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LD0LA_0LE1LD_0LF0LG_0LB0RB_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6954_24 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB0RF_0LB0RE_1LF---_0LA1RG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB0LF_0RB0LE_1RF---_0RA1LG_1LD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
