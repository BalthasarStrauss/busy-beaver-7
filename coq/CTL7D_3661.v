(* CTL7D_3661.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3661) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_00 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RC0RD_1LB0RE_1LF1RA_1LG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1LC0LD_1RB0LE_1RF1LA_1RG---_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_01 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RC0RD_1LE0RF_1LA0LB_1LB1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1LC0LD_1RE0LF_1RA0RB_1RB1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3661_02 : ~halts (TM_from_str "1RB0LG_0LC1RA_---1LD_1LE0LF_1RF1LB_1RB1LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LA_---1RD_1RE0RF_1LF1RB_1LB1RG_1RF0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_03 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE---_1LF0LG_0LA1LF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RE---_1RF0RG_0RA1RF_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_04 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD---_1RE0LA_1RF1RC_1LA0LE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD---_1LE0RA_1LF1LC_1RA0RE_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_05 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD0RB_1RE0LF_1LB0LE_0LA1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_0LD0LB_1LE0RF_1RB0RE_0RA1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_06 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD---_1LA0LD_1LF1RD_1RG0LA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD---_1RA0RD_1RF1LD_1LG0RA_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_07 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD---_1LD0LE_1RA0LA_1RA1LG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD---_1RD0RE_1LA0RA_1LA1RG_1LB1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_08 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LB_1RE0RC_1RB1LA_1LD1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RB_1LE0LC_1LB1RA_1RD1RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LA1LD_1RE---_1LB1LF_0LE1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RA1RD_1LE---_1RB1RF_0RE1LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LA1LD_0LE1LC_1RF0LE_1RA1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0RA1RD_0RE1RC_1LF0RE_1LA1RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_11 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LD1LA_1RE1LD_0RB1LF_---0LA_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0RD1RA_1LE1RD_0LB1RF_---0RA_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3661_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_---1RE_1RG1RF_0RA1LB_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_---1LE_1LG1LF_0LA1RB_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA1LD_0LC0LD_1RA0RF_1RC0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA1RD_0RC0RD_1LA0LF_1LC0LE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3661_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1RD_0RA0RB_1LA0LB_1RG---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE1LD_0LA0LB_1RA0RB_1LG---_0LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_15 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0RC1RB_1LA---_0RB1LA_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0LC1LB_1RA---_0LB1RA_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_16 : ~halts (TM_from_str "1RB0LG_1LC1LE_0RD0LB_1LA0RE_0LF1LE_1RC1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0LD0RB_1RA0LE_0RF1RE_1LC1RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_17 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LF1LD_1LE1LC_1LC1RA_1RA0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_0RF1RD_1RE1RC_1RC1LA_1LA0RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_18 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LA0LD_1LE1LD_1LF0RB_1RB1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RA0RD_1RE1RD_1RF0LB_1LB1RB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_19 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LA_1RE0RC_1LF0LG_1LB1LC_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RA_1LE0LC_1RF0RG_1RB1RC_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_20 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD1RA_---0LE_0LG0LF_0LB1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD1LA_---0RE_0RG0RF_0RB1LG_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_21 : ~halts (TM_from_str "1RB0LG_1RC0LF_0RD1RA_1LE0RA_0LC---_1LB1LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0LD1LA_1RE0LA_0RC---_1RB1RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_22 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RE_1LB---_1RF0RE_1LA0RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LE_1RB---_1LF0LE_1RA0LD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_23 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RG_0LE---_1LF0RF_0LA1LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LG_0RE---_1RF0LF_0RA1RF_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3661_24 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD---_0LD1RE_1LF0RA_1RC1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD---_0RD1LE_1RF0LA_1LC1RG_1LA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
