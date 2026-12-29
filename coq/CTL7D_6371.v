(* CTL7D_6371.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6371) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_00 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LA_1LE1RB_0RB0LF_0LE0LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RA_1RE1LB_0LB0RF_0RE0RG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_01 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RA_1LE0LF_0RB0LF_1LG1LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LA_1RE0RF_0LB0RF_1RG1RA_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_02 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RG_1LE0LF_0RB0LF_1LG1LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LG_1RE0RF_0LB0RF_1RG1RA_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_03 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LE0LF_0LE1RD_1LB1RA_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RE0RF_0RE1LD_1RB1LA_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_04 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RB_0LD1LE_0LB0RC_0LG0LA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LB_0RD1RE_0RB0LC_0RG0RA_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_05 : ~halts (TM_from_str "1RB---_1LB0LC_0RD0LE_1RE0RF_1LA1RF_1RG0LB_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_0LD0RE_1LE0LF_1RA1LF_1LG0RB_1RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_06 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LC0LE_0LF0RG_1RG0RF_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1RA_0RC0RE_0RF0LG_1LG0LF_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_07 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RE_1LE1RB_1RG0LF_0RA1LD_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LE_1RE1LB_1LG0RF_0LA1RD_0LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RA_1LE1RD_0LB1LG_1LB0RC_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LA_1RE1LD_0RB1RG_1RB0LC_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_09 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RA_1RC0LE_0RA0LF_0LD1LG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LA_1LC0RE_0LA0RF_0RD1RG_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LE_0LD1RE_0RA1LB_0RB0RG_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RE_0RD1LE_0LA1RB_0LB0LG_0LC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_11 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD0RE_1LB---_0RF0RE_0RD0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD0LE_1RB---_0LF0LE_0LD0RG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_12 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LA1RD_0LD1RE_0RF0RE_1LD1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RA1LD_0RD1LE_0LF0LE_1RD1RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6371_13 : ~halts (TM_from_str "1RB0LB_1LC1RA_0LD0LC_1RE1LD_0RA1RF_1RG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_0RD0RC_1LE1RD_0LA1LF_1LG0LE_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RB0LF_1LA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LB0RF_1RA1RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_15 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_0LE1LB_0LF1RE_0RF1RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD---_0RE1RB_0RF1LE_0LF1LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_16 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0RG_1LG1LE_0RE0LF_1LA---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD0LG_1RG1RE_0LE0RF_1RA---_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_17 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LC0RD_---1LE_0LE1RA_0RA0RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1RC0LD_---1RE_0RE1LA_0LA0LG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_18 : ~halts (TM_from_str "1RB0LD_0RC0RB_0RD0LG_1LE1RF_0LE1LA_1RA---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_0LD0RG_1RE1LF_0RE1RA_1LA---_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_19 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RG_1LE0RG_---1LF_1LA1RG_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LG_1RE0LG_---1RF_1RA1LG_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_20 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_0LF1RB_0RB0RE_0LD---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LE_0RF1LB_0LB0LE_0RD---_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_21 : ~halts (TM_from_str "1RB0LE_0LB1LC_0LD0RA_0RA1LG_0RF0LC_1RD---_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1RC_0RD0LA_0LA1RG_0LF0RC_1LD---_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6371_22 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1LG_1LA0RF_0LE1RC_0RC1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1RG_1RA0LF_0RE1LC_0LC1LE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_23 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_0LD1LE_0LB0RC_0LA0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_0RD1RE_0RB0LC_0RA0RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6371_24 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LE1RD_1LA0RC_1LE1LD_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RC_1RE1LD_1RA0LC_1RE1RD_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
