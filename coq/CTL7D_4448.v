(* CTL7D_4448.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4448) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_00 : ~halts (TM_from_str "1RB---_0LC1RE_0RF0RD_1LA0LD_1LF0RF_0RB0LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LF0LD_1RA0RD_1RF0LF_0LB0RG_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_01 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RG_0LD1LA_0LF1LF_0LA0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LG_0RD1RA_0RF1RF_0RA0RE_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_02 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1RB0LE_0LE1LF_1LA0LF_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1LB0RE_0RE1RF_1RA0RF_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LC0LD_0RE0RF_1LG0LC_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1RC0RD_0LE0LF_1RG0RC_0RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_04 : ~halts (TM_from_str "1RB---_1LC1RG_0RG0RD_1LE1RD_0LE1LF_1LA0LF_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LG0LD_1RE1LD_0RE1RF_1RA0RF_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4448_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_1LA0LE_1LG0LD_0RF0RE_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_1RA0RE_1RG0RD_0LF0LE_0RG1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_06 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_0LE0RB_0LF0RE_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_0RE0LB_0RF0LE_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_07 : ~halts (TM_from_str "1RB0LA_0LC0LE_1RD0RD_1LE0RG_1LF1LA_1RD---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_1LD0LD_1RE0LG_1RF1RA_1LD---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4448_08 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RD1RD_0RD1RE_1LB0LF_0LG1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LD1LD_0LD1LE_1RB0RF_0RG1RA_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_09 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LF0LD_1RE---_0RE0RB_1RB---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RF0RD_1LE---_0LE0LB_1LB---_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_10 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RD_0LG0LE_1LA1LF_1LB---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LD_0RG0RE_1RA1RF_1RB---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_1RE0LF_0RF1RC_1LG1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_1LE0RF_0LF1LC_1RG1RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_0LD1LE_0LC1RF_0RF1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_0RD1RE_0RC1LF_0LF1RG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_13 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RA_1LC0RD_1LF---_0LA1RG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LA_1RC0LD_1RF---_0RA1LG_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0LG_0RA1LA_1LF---_0LG1LC_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD0RG_0LA1RA_1RF---_0RG1RC_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_15 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LC1LD_1LE0LG_1RA0LA_---0RA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RC1RD_1RE0RG_1LA0RA_---0LA_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_16 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1RG_0LD1LA_0RE0RC_1RC0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD1LG_0RD1RA_0LE0LC_1LC0RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_17 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0LD_1LE---_1LA0RB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE0RD_1RE---_1RA0LB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4448_18 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0LA_1RA1LE_0LC0LE_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0RA_1LA1RE_0RC0RE_1RD0LG_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_19 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_1RE1LA_0RA1LC_1LE1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_1LE1RA_0LA1RC_1RE1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_20 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LA0LD_1RE---_0RE0RB_0LD1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RA0RD_1LE---_0LE0LB_0RD1RG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_21 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LC1RD_1RE1LD_0RB1RF_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RC1LD_1LE1RD_0LB1LF_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_22 : ~halts (TM_from_str "1RB0LG_1RC1RD_1RD0LE_0RE1RG_1LF1LA_1RE---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1LD0RE_0LE1LG_1RF1RA_1LE---_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_23 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1RD1LE_1RC1LF_0LC---_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1LD1RE_1LC1RF_0RC---_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4448_24 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RE1LD_1LB1LF_1RA0LB_1LG---_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_0LE1RD_1RB1RF_1LA0RB_1RG---_0LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
