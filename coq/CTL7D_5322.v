(* CTL7D_5322.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5322) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_00 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0LD_1RE---_0RE0RB_1RB0LF_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RF0RD_1LE---_0LE0LB_1LB0RF_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_01 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1LE0LD_1RF---_0RF1RG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1RE0RD_1LF---_0LF1LG_0RB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_02 : ~halts (TM_from_str "1RB---_1LC0RC_---0RD_0LE1LD_1RF0LF_1RG1LC_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_---0LD_0RE1RD_1LF0RF_1LG1RC_1RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_03 : ~halts (TM_from_str "1RB---_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_04 : ~halts (TM_from_str "1RB---_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_05 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1RB_0RE0RB_1RF0LG_0RB---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1LB_0LE0LB_1LF0RG_0LB---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5322_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LC_1RE1RG_1RF1RD_1LG0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RC_1LE1LG_1LF1LD_1RG0RB_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_07 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_1LE0RB_0LB0LF_0RD1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LD0RC_1RE0LB_0RB0RF_0LD1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_08 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_1LE0RB_0LB0LF_1RE0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LD0RC_1RE0LB_0RB0RF_1LE0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_09 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_1LE0RB_0LB0LF_1RE0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LD0RC_1RE0LB_0RB0RF_1LE0RG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_10 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5322_11 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF1RC_1RD1LA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF1LC_1LD1RA_0RC0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LB_0LD0RF_0RA1RE_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RB_0RD0LF_0LA1LE_------") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RE1LD_0RB1LG_0LF1LE_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE1RD_0LB1RG_0RF1RE_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5322_14 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_0RE1LB_1LA1LD_1RB0RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RB_0LE1RB_1RA1RD_1LB0LG_1LE0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_15 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RB_1RF0LC_0RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LB_1LF0RC_0LG0RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_16 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RB_1RF0LC_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LB_1LF0RC_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_17 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_0RE1LG_0RB1RE_1LB0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RD_0LE1RG_0LB1LE_1RB0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5322_18 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_1RE0LD_0RB0RC_0RG1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1LC_1LE0RD_0LB0LC_0LG1RC_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_19 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1RD_0RB1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RF1LD_0LB1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_20 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE---_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_0RE---_0LE1LF_1RG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_21 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE1LG_1RF1LB_1RB0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_1RE1RG_1LF1RB_1LB0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5322_22 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_1LE0LB_1RF1RE_---0RB_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_1RE0RB_1LF1LE_---0LB_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_23 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_1RE---_0RF0LF_0LB0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_1LE---_0LF0RF_0RB0LG_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5322_24 : ~halts (TM_from_str "1RB---_1LC0RG_1LG1RD_0RB1LE_---0LF_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RG1LD_0LB1RE_---0RF_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
