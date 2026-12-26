(* CTL7D_1291.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1291) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE1LD_0LC0LE_1LA1RE_---0RE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE1RD_0RC0RE_1RA1LE_---0LE_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_0LE0RB_1RA0LD_---1RE_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA0RD_0RE0LB_1LA0RD_---1LE_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_0LE---_0LC1LD_0RB0RA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA1RD_0RE---_0RC1RD_0LB0LA_0RC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_0LE---_0LC1RE_0RB0RA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA1RD_0RE---_0RC1LE_0LB0LA_0RC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_0LE---_0LC1RG_0RB0RA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA1RD_0RE---_0RC1LG_0LB0LA_0RC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD1LB_0LE0LD_1RF0LC_0RA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD1RB_0RE0RD_1LF0RC_0LA0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1291_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD1LB_1RE0LE_1RF0RB_0LA1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD1RB_1LE0RE_1LF0LB_0RA1LE_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1291_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD1LB_1RE0LE_1RF0RB_0LA1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD1RB_1LE0RE_1LF0LB_0RA1LE_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1291_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0LB1LA_0RB---_1LB1RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0RB1RA_0LB---_1RB1LG_1RD0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1291_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LB1LA_1LA0LB_0RC0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RB1RA_1RA0RB_0LC0LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1291_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LB1LA_1LA0RA_0RC0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RB1RA_1RA0LA_0LC0LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RA1LD_1LE1RB_0LC0LA_0LF0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LA1RD_1RE1LB_0RC0RA_0RF0LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RC1LD_1LE1RB_0LC0LA_0LF0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LC1RD_1RE1LB_0RC0RA_0RF0LD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_13 : ~halts (TM_from_str "1RB1LG_1LC0RG_0LD1LB_0LE0LG_1RF0RA_1LA---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_0RD1RB_0RE0RG_1LF0LA_1RA---_1LE0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1291_14 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LA0LD_0LE1LE_1RF1LG_0RB---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1RA0RD_0RE1RE_1LF1RG_0LB---_1RC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_15 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LD1LC_0LE---_0RF1LF_1LA0LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1RD1RC_0RE---_0LF1RF_1RA0RE_0RA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_16 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LD1RC_1LE0LD_1LF0RC_1RA---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1RD1LC_1RE0RD_1RF0LC_1LA---_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_17 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LE0LD_0RB1LG_1LF---_1RA0LA_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1RE0RD_0LB1RG_1RF---_1LA0RA_0RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_18 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LF0RD_0LG0LE_0RB0LC_1LD---_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1RF0LD_0RG0RE_0LB0RC_1RD---_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_19 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RA1RD_0RB1LE_---0LF_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1LA1LD_0LB1RE_---0RF_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_20 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RD0LC_1RE---_0RF1RA_0LB1RA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1LD0RC_1LE---_0LF1LA_0RB1LA_1LB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_21 : ~halts (TM_from_str "1RB1LG_1LC1LA_0LD1LB_1RE0LB_0RF0RE_0LA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_0RD1RB_1LE0RB_0LF0LE_0RA0LD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_22 : ~halts (TM_from_str "1RB1LG_1LC1LA_0RE0LD_0LB0RF_1LD1RF_0RC1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_0LE0RD_0RB0LF_1RD1LF_0LC1LC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1291_23 : ~halts (TM_from_str "1RB1LG_1LC1LA_0RE1RD_---0RE_1LF1RG_0LB0LG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_0LE1LD_---0LE_1RF1LG_0RB0RG_1RE0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1291_24 : ~halts (TM_from_str "1RB1LG_1LC1LA_1LA1RD_0RC1LE_---0LF_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1RA1LD_0LC1RE_---0RF_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
