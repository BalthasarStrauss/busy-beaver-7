(* CTL7D_6584.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6584) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_00 : ~halts (TM_from_str "1RB0RC_1LA---_1RE1LD_0LC0LD_1LF0LF_0RG1RF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE1RD_0RC0RD_1RF0RF_0LG1LF_1LA0LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_01 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF1LD_0RE1LB_---0LC_1RA0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF1RD_0LE1RB_---0RC_1LA0RB_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_02 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RF_0LE1RG_1LC0LC_1LF1LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD1LF_0RE1LG_1RC0RC_1RF1RE_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_03 : ~halts (TM_from_str "1RB0RD_0LC1LF_1LD1RD_1RE1RC_1LB1RA_---1LG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RF_1RD1LD_1LE1LC_1RB1LA_---1RG_1LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_04 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD1RF_0LE0LB_1RA0LF_0LE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD1LF_0RE0RB_1LA0RF_0RE1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6584_05 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_1LA0LB_0RF0RG_1RD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RB_1RA0RB_0LF0LG_1LD0LA_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_06 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1RG_1LE0LA_0LF---_0RB0LB_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1LG_1RE0RA_0RF---_0LB0RB_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_07 : ~halts (TM_from_str "1RB0RE_0RC1RB_0RD1RB_1LE0LG_0LF0LD_1LA0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_0LD1LB_1RE0RG_0RF0RD_1RA0RB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_08 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RA0RD_---1LB_1RF0LF_1LG1RC_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0LA0LD_---1RB_1LF0RF_1RG1LC_0RB1LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC1RG_1RA0LC_0RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_1RC1LG_1LA0RC_0LA1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_10 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0RA_0LE1LE_1LB1LF_0LD---_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD0LA_0RE1RE_1RB1RF_0RD---_0LF0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_11 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LA_0LA1LD_1RB1RA_---0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RA_0RA1RD_1LB1LA_---0RG_0RE0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6584_12 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_1RB1LB_1LF1RE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_1LB1RB_1RF1LE_1LG1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_13 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RC_1LE0RE_1LF0LC_1RG1RA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LC_1RE0LE_1RF0RC_1LG1LA_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_14 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_1RG0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_1LG0LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_15 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA0RD_0LB0LE_1LD1RG_1RE---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA0LD_0RB0RE_1RD1LG_1LE---_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_16 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1RE---_1LF1RC_0LG0LE_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1LE---_1RF1LC_0RG0RE_0LD0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA0LE_0RF1LA_0RC0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1LA0RE_0LF1RA_0LC0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_18 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LD_1LE0LC_1RA1LG_1RE1LF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RD_1RE0RC_1LA1RG_1LE1RF_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_19 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RG_0LE1LD_1RE1RA_0RD1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1LG_0RE1RD_1LE1LA_0LD1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_20 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD0RD_1LE1RA_1LB0LB_0RG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1LD0LD_1RE1LA_1RB0RB_0LG1LB_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_21 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD0RA_1LE0LE_1RB0LD_1LB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD0LA_1RE0RE_1LB0RD_1RB0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_22 : ~halts (TM_from_str "1RB0RF_1RC1LC_1RD1RC_1LE0LE_1LA0LF_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1LD1LC_1RE0RE_1RA0RF_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6584_23 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD---_0LE1RD_1RA0LF_1LE1LF_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_0RD---_0RE1LD_1LA0RF_1RE1RF_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6584_24 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RD_0RA1LE_1LF0RE_0LC1LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD1LD_0LA1RE_1RF0LE_0RC1RG_1LE0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
