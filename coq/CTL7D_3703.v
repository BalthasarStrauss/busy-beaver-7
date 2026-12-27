(* CTL7D_3703.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3703) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3703_00 : ~halts (TM_from_str "1RB0RA_0RC0LC_1LD1RA_1LE1RD_1RG0LF_1LB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_1RD1LA_1RE1LD_1LG0RF_1RB0RE_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_01 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RA_1LE1LG_0RF0LD_0LC1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LA_1RE1RG_0LF0RD_0RC1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_02 : ~halts (TM_from_str "1RB0RA_0RC1LC_1LD0RF_1LE---_1RA1LF_0LG1LF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RC_1RD0LF_1RE---_1LA1RF_0RG1RF_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD0LB_1RE0RC_0RA---_1LG1LB_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LD0RB_1LE0LC_0LA---_1RG1RB_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_04 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RF0LD_1LE---_1LB0LD_1RB0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_0LF0RD_1RE---_1RB0RD_1LB0LG_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE0LD_0LC0LA_1RA0RF_1LG0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LE0RD_0RC0RA_1LA0LF_1RG0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3703_06 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RC1LA_0LG0LE_0LF0LA_0LC1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_1LC1RA_0RG0RE_0RF0RA_0RC1RD_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1RD_1LF0LC_1LA0LG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE1LD_1RF0RC_1RA0RG_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3703_08 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RB_0LE0LA_0LG0LF_1RC1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1LB_0RE0RA_0RG0RF_1LC1RC_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_09 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LE_1RE1LA_1LC0LE_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_0LD0RE_1LE1RA_1RC0RE_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_10 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD0LE_1LE1RA_1LC1RF_0LG---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_0LD0RE_1RE1LA_1RC1LF_0RG---_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_11 : ~halts (TM_from_str "1RB0RB_0LC0RE_1LE1LD_1LC1RA_1RF0LA_0RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_1RE1RD_1RC1LA_1LF0RA_0LG0LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_12 : ~halts (TM_from_str "1RB0RB_0LC1RC_0RA1RD_1LE---_0LF0LE_1LA1LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LC_0LA1LD_1RE---_0RF0RE_1RA1RG_0RE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_13 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RB1LD_1LC0LA_0RG1RF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LE_1LB1RD_1RC0RA_0LG1LF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3703_14 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD1RF_1LE1LG_0LA0LB_1LB0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD1LF_1RE1RG_0RA0RB_1RB0LA_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_15 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD1RA_1LE0RG_0LF1LB_1LA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD1LA_1RE0LG_0RF1RB_1RA0RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_16 : ~halts (TM_from_str "1RB0RB_0RC0LF_1RD0LG_0LE0RA_0RB1LF_1LB0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RF_1LD0RG_0RE0LA_0LB1RF_1RB0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_17 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RG_0LE0LF_1RG1LF_1RD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD1LG_0RE0RF_1LG1RF_1LD0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_18 : ~halts (TM_from_str "1RB0RB_0RC1RD_1RD0LD_1RE1LG_1LF1LA_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LD_1LD0RD_1LE1RG_1RF1RA_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_19 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LC0LD_1RE0LF_0RA0RF_1RD1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RC0RD_1LE0RF_0LA0LF_1LD1LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_20 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD0LC_1LE0LG_0LF0LD_1LA0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1RD0RC_1RE0RG_0RF0RD_1RA0RC_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3703_21 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RE1LD_0LB1LG_0LD0RF_1RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LE1RD_0RB1RG_0RD0LF_1LA0RE_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_22 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RF0LD_0LE1LC_1LB0LG_1RD1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LF0RD_0RE1RC_1RB0RG_1LD1LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_23 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LA0LD_1RE0LE_0RB0LG_0LD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RA0RD_1LE0RE_0LB0RG_0RD0RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3703_24 : ~halts (TM_from_str "1RB0RB_1LC0RG_0RE0LD_0LB1LF_0RA1RA_1LD---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0LE0RD_0RB1RF_0LA1LA_1RD---_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
