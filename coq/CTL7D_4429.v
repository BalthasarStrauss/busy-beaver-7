(* CTL7D_4429.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4429) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_00 : ~halts (TM_from_str "1RB---_0LC1RC_0RD1RD_1LE1RB_1LA0LF_1LG1LF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_0LD1LD_1RE1LB_1RA0RF_1RG1RF_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_01 : ~halts (TM_from_str "1RB---_0LC1RD_0RE1LA_1LD0RE_0RB1LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0LE1RA_1RD0LE_0LB1RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_02 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LE_0LC1LE_1LF1LA_0RD0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RE_0RC1RE_1RF1RA_0LD0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_03 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LE_1LC1LE_1LF1LA_0RD0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RE_1RC1RE_1RF1RA_0LD0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_04 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LG_0RE0LD_1LG1LF_0LF1RC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RG_0LE0RD_1RG1RF_0RF1LC_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_05 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1RE0LF_1RB0RG_0RG1LE_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RA0RD_1LE0RF_1LB0LG_0LG1RE_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_06 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_0LE0LC_1RA0RG_1RB0RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_0RE0RC_1LA0LG_1LB0LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_07 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RC_0LE0RF_1RF1LE_1LB0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LC_0RE0LF_1LF1RE_1RB0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4429_08 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_0LD0LE_0RB1LF_0LA0LF_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LG_0RD0RE_0LB1RF_0RA0RF_0LG1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_09 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1LG_0LA0LE_1LE0LF_1LA1LF_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0RD1RG_0RA0RE_1RE0RF_1RA1RF_0LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_10 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LB_1LF0LE_0RB1LF_1RG0LD_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RB_1RF0RE_0LB1RF_1LG0RD_1RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_11 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RD0LD_1RE1LF_0RE0RB_1LG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1LD0RD_1LE1RF_0LE0LB_1RG1RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LA_1LB---_0RE0RF_1LG1RC_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1RA_1RB---_0LE0LF_1RG1LC_0RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RB0LD_1LA0LE_1LF0RA_---1LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LB0RD_1RA0RE_1RF0LA_---1RG_1LC1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4429_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RB_1LE1LE_0LA1LC_0RG1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LB_1RE1RE_0RA1RC_0LG1LC_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_15 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_0LD1LE_1LC0LE_0RF0RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA---_0RD1RE_1RC0RE_0LF0LG_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_16 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LA0RD_1LB1RC_0LE1LF_1LG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RA0LD_1RB1LC_0RE1RF_1RG0RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_17 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LF1LD_1LE1LB_1RA0LG_1LA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RF1RD_1RE1RB_1LA0RG_1RA0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4429_18 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RC_1LE1RD_0LF0LG_0LA0RD_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LC_1RE1LD_0RF0RG_0RA0LD_1LB1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_19 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LB0LA_1RE0LD_1LA0LB_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1RB0RA_1LE0RD_1RA0RB_1LG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_20 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0RG_0RE---_1LA0LC_1LE1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD0LG_0LE---_1RA0RC_1RE1RF_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_21 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RF1LD_1LE1LG_0LC---_1RA0LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LF1RD_1RE1RG_0RC---_1LA0RB_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_22 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_1RF0LE_---0LC_0RA1LG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1LD0RB_1LF0RE_---0RC_0LA1RG_0LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_23 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD0RE_0RF1LC_---0LC_1RA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD0LE_0LF1RC_---0RC_1LA1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4429_24 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD0LA_1LD0RE_0RB1LA_---1LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD0RA_1RD0LE_0LB1RA_---1RG_0RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
