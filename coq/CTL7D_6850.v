(* CTL7D_6850.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6850) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_00 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RG_0LF1RE_1LA0RF_1LC1RE_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LG_0RF1LE_1RA0LF_1RC1LE_0LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_01 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RC_0LC1LE_1LF1RG_0LA---_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LC_0RC1RE_1RF1LG_0RA---_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_02 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RC_0LC1LE_1LF1RG_0LA0RE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LC_0RC1RE_1RF1LG_0RA0LE_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_03 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RF_1LE0LG_0LA1RF_0RG0LA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LF_1RE0RG_0RA1LF_0LG0RA_1RC0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_04 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA0RB_0LF1RE_1LB1LB_---0LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA0LB_0RF1LE_1RB1RB_---0RG_0LG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_05 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LD1LF_1RG0LE_1LC1LB_---1LA_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_0RD1RF_1LG0RE_1RC1RB_---1RA_0LG0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_06 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1RF_1LC1LE_0LD0LG_0RA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA1LF_1RC1RE_0RD0RG_0LA0LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_07 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0LG_0LE0RE_1LA1LF_0RC---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0RG_0RE0LE_1RA1RF_0LC---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6850_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LC_0RE0LD_1LF1RF_1RG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RC_0LE0RD_1RF1LF_1LG1LD_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LC0RA_0LA0LE_1LG1LF_1RB---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RC0LA_0RA0RE_1RG1RF_1LB---_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD0LB_1LA0RE_0RG0RF_0LG1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1LD0RB_1RA0LE_0LG0LF_0RG1RF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6850_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_0RC1LC_1RF1LA_0RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_0LC1RC_1LF1RA_0LG0RF_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1RG1RE_1RD0LF_---0LC_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1LG1LE_1LD0RF_---0RC_1LB1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_13 : ~halts (TM_from_str "1RB1LD_1RC1LD_0RD1LG_0LE0RE_1LB0LF_1RG---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_0LD1RG_0RE0LE_1RB0RF_1LG---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_14 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD0LG_0LE0RE_1LA0LF_1LD---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD0RG_0RE0LE_1RA0RF_1RD---_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_15 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD1LG_0LE0RE_1LA0LF_1LD---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD1RG_0RE0LE_1RA0RF_1RD---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6850_16 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD0RE_1LA1LC_1LE1RF_0RG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD0LE_1RA1RC_1RE1LF_0LG0RD_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6850_17 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LD1LB_1RE1LB_0LB0RF_1RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LA_1RD1RB_1LE1RB_0RB0LF_1LG0LD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_18 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0LD_1RE1LA_1RC1RF_0RD1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1RA0RD_1LE1RA_1LC1LF_0LD1RC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_19 : ~halts (TM_from_str "1RB1LE_0RC0LA_0RD0RG_1RE0LE_1RF1LD_1LA0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_0LD0LG_1LE0RE_1LF1RD_1RA0LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_20 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_1LA1LB_1LA1RC_1RG1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_1RA1RB_1RA1LC_1LG1LE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_21 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD---_1RE0RE_1LF0LG_0LD1LA_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD---_1LE0LE_1RF0RG_0RD1RA_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_22 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LE_1LD1LA_0LF0RC_1RG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RE_1RD1RA_0RF0LC_1LG1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_23 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0RC_1RG1LF_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0LC_1LG1RF_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6850_24 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RE_0LA1RF_1LA1RG_0RD0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LE_0RA1LF_1RA1LG_0LD0RD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
