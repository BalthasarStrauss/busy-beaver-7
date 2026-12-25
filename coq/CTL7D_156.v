(* CTL7D_156.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 156) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_00 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD0RB_1LE0LB_0LF0LD_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LD0LB_1RE0RB_0RF0RD_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_01 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RG0RD_1LE0LB_0LF0LD_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LG0LD_1RE0RB_0RF0RD_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_02 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LD1RC_0RF0LE_1LB0LG_0RA1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_1RD1LC_0LF0RE_1RB0RG_0LA1LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_03 : ~halts (TM_from_str "1RB1RD_0LC0RF_0LA1LD_1RA1LE_0LC1LB_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_0RA1RD_1LA1RE_0RC1RB_1LG1RF_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_04 : ~halts (TM_from_str "1RB1RD_0LC0RF_0RE0LD_1LC1LG_1LA1RC_1RA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_0LE0RD_1RC1RG_1RA1LC_1LA0LE_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_05 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1RC_0RF0LE_1LB0LA_0RA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1LC_0LF0RE_1RB0RA_0LA1LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_06 : ~halts (TM_from_str "1RB1RD_0LC1LC_1RD0LB_0LE0LG_1RE0RF_1LD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RC_1LD0RB_0RE0RG_1LE0LF_1RD1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_07 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RD_0RE0LG_1RF1LB_1LD1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD1LD_0LE0RG_1LF1RB_1RD1RE_1RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_08 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RF_0RE0LG_1LB1RD_1LD1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD1LF_0LE0RG_1RB1LD_1RD1RE_1RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_156_09 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LC1LA_0RB1LE_---0LF_1LB0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RA_1RC1RA_0LB1RE_---0RF_1RB0RG_1RD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_10 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0LB_1LE1RG_0LA1LF_0LE---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD0RB_1RE1LG_0RA1RF_0RE---_1RC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_11 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1LF_0RE0RF_0LG1LB_1RA0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1RF_0LE0LF_0RG1RB_1LA0RC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_12 : ~halts (TM_from_str "1RB1RD_0RC0RG_1RD1LG_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1LD1RG_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_13 : ~halts (TM_from_str "1RB1RD_0RC0RG_1RD1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1LD1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_14 : ~halts (TM_from_str "1RB1RD_0RC1LA_1RD1LG_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RA_1LD1RG_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_15 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_16 : ~halts (TM_from_str "1RB1RD_0RC1LB_1RD1LG_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_1LD1RG_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_17 : ~halts (TM_from_str "1RB1RD_0RC1LC_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RC_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_18 : ~halts (TM_from_str "1RB1RD_0RC1LC_1RD0LB_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RC_1LD0RB_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_19 : ~halts (TM_from_str "1RB1RD_0RC1LF_0RD1RF_1LE1RB_1LC0LG_0RA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_0LD1LF_1RE1LB_1RC0RG_0LA0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_20 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LC1LD_0LE0LD_1RF0RA_1RE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LD_1RC1RD_0RE0RD_1LF0LA_1LE1LG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_21 : ~halts (TM_from_str "1RB1RD_1LB1RC_1RE0LD_1RF0LC_1LC0RG_0RA0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1LC_1LE0RD_1LF0RC_1RC0LG_0LA0LF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_22 : ~halts (TM_from_str "1RB1RD_1LC---_0RE0RA_1LE1RC_0LF1LF_0RG0LE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0LE0LA_1RE1LC_0RF1RF_0LG0RE_0RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_156_23 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1LD_1RE0RE_0RA0LF_1LC0LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RE1RD_1LE0LE_0LA0RF_1RC0RG_1RE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_156_24 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RC0RA_0RE---_0RF1RF_1LG0LA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LC0LA_0LE---_0LF1LF_1RG0RA_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
