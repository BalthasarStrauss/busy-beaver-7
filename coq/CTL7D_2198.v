(* CTL7D_2198.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2198) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_00 : ~halts (TM_from_str "1RB1RE_1LC---_1LE0RD_1RC1LD_1RB1LF_1LA0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RE0LD_1LC1RD_1LB1RF_1RA0RG_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_01 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0LE1RF_0RG---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0RE1LF_0LG---_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_02 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LD_0RB1RA_0LE0RC_---1LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RD_0LB1LA_0RE0LC_---1RG_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE0LD_1RC0LG_1RF0LB_1RA---_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE0RD_1LC0RG_1LF0RB_1LA---_1RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC0LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC0RG_0LD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RA0LF_1LA0LB_1LG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LA0RF_1RA0RB_1RG---_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2198_06 : ~halts (TM_from_str "1RB1RE_1LC0RB_0RE0LD_1LA0LF_1RA0LC_1LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0LE0RD_1RA0RF_1LA0RC_1RE1RG_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_07 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC0LE_1RF1LC_1RG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC0RE_1LF1RC_1LG0LA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_08 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_09 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0RE_0LG1RF_0RC---_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0LE_0RG1LF_0LC---_1RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RG1RF_0RC---_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LG1LF_0LC---_1LF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_11 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LC1LD_1LA1LC_0RF0RD_0RB0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RC1RD_1RA1RC_0LF0LD_0LB0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LD_1RE0LC_1RB---_1RG1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD0RD_1LE0RC_1LB---_1LG1LG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_13 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RD0LB_1LB1RD_0LD0RF_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LD0RB_1RB1LD_0RD0LF_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_14 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RD0RE_1RF0LB_1RA0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_1LD0LE_1LF0RB_1LA0LG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LG1LD_1LE0RF_0RB0RG_1LF1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RG1RD_1RE0LF_0LB0LG_1RF1LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_16 : ~halts (TM_from_str "1RB1RE_1LC1RG_---1LD_1LE0RA_0LF0LC_0RA0LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_---1RD_1RE0LA_0RF0RC_0LA0RD_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_17 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD0LC_1RE1RD_1LF0RE_1RA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RD0RC_1LE1LD_1RF0LE_1LA0RF_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_18 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RF_1LE1LD_0RF0LG_1RA0LA_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD1LF_1RE1RD_0LF0RG_1LA0RA_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2198_19 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_1LE1RC_0LF0LE_1RF0RA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_1RE1LC_0RF0RE_1LF0LA_1RC0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_20 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD1RA_1LG1LE_1RF0LB_---0RD_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD1LA_1RG1RE_1LF0RB_---0LD_0LC1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_21 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD0LA_1LB1RE_1RC0LG_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD0RA_1RB1LE_1LC0RG_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_22 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LA0LB_1RE0LE_1RC1LG_1RE1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RA0RB_1LE0RE_1LC1RG_1LE1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_23 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RG_1LE0LC_1RA1LD_1LF1RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LG_1RE0RC_1LA1RD_1RF1LG_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2198_24 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD---_0LE0RE_1LF1RE_0RA0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1LD---_0RE0LE_1RF1LE_0LA0RG_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
