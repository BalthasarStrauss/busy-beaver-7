(* CTL7D_6382.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6382) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6382_00 : ~halts (TM_from_str "1RB1LD_1LC1LB_0LF1RA_---0RE_0RB1RE_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0RF1LA_---0LE_0LB1LE_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_01 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LA1LA_0LE0RB_0LG1LF_0RD---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RA1RA_0RE0LB_0RG1RF_0LD---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0RA1RB_1LG---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RE_1RF0RA_0LA1LB_1RG---_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6382_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RC_0LD1LE_1LF---_1LG0LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LC_0RD1RE_1RF---_1RG0RG_0RC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6382_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LA1RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6382_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD0RB_1LD0RA_0LA1RC_1LG---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_0LD0LB_1RD0LA_0RA1LC_1RG---_1RG0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RB_1LE1RC_0RD0LF_0LA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LB_1RE1LC_0LD0RF_0RA0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RC_1LE1LG_1LA0LF_1LD0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LC_1RE1RG_1RA0RF_1RD0RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_08 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD---_0LD1RA_0RG0RF_1RC0RE_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD---_0RD1LA_0LG0LF_1LC0LE_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_09 : ~halts (TM_from_str "1RB1LF_0LB1RC_1RD0RC_1RE0LA_1LF1LC_1LF0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_1LD0LC_1LE0RA_1RF1RC_1RF0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_10 : ~halts (TM_from_str "1RB1LF_0LC0LB_1LD1LC_1RE0LA_1RG1RD_0RE1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RB_1RD1RC_1LE0RA_1LG1LD_0LE1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_11 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0RB_1LE---_0LE1RA_1LB0RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0LB_1RE---_0RE1LA_1RB0LG_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_12 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA1LD_1LE0RB_1RD0LF_0LG---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LA1RD_1RE0LB_1LD0RF_0RG---_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_13 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RB_1LE1RG_0RF0LD_0LA1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1LB_1RE1LG_0LF0RD_0RA1LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_14 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD---_1LD0LE_0LE1RA_0RG0RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD---_1RD0RE_0RE1LA_0LG0LF_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_15 : ~halts (TM_from_str "1RB1RA_1LC1LE_---1LD_1LE1LF_1RE0RA_0LE0LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_---1RD_1RE1RF_1LE0LA_0RE0RG_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_16 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA0LD_0RE1LF_0RD1LF_1LB0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA0RD_0LE1RF_0LD1RF_1RB0RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_17 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0RE---_1LF0LA_1LG0RB_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0LE---_1RF0RA_1RG0LB_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_18 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LF_1LD1LE_1LF0LA_0LG1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RF_1RD1RE_1RF0RA_0RG1RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_19 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1RB1LF_0LC1RD_---1LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_1LB1RF_0RC1LD_---1RG_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_20 : ~halts (TM_from_str "1RB1RC_1LA---_1LD0RC_0RA1LE_0LE0LF_1RB0LG_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RD0LC_0LA1RE_0RE0RF_1LB0RG_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_21 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RD1LB_---0RE_1LG1RF_0RA1RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LD1RB_---0LE_1RG1LF_0LA1LG_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_22 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RG1LD_0RE1LB_1LB1RE_---0LC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LG1RD_0LE1RB_1RB1LE_---0RC_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6382_23 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RE0LA_0RG1LF_0RB0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LE0RA_0LG1RF_0LB0LF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6382_24 : ~halts (TM_from_str "1RB1RE_0LC---_1LE1LD_1RE0LG_0RF0RE_1RA1LC_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RE1RD_1LE0RG_0LF0LE_1LA1RC_0RG1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
