(* CTL7D_5288.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5288) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_00 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0LC_1RE---_0RE1RF_1LB0RE_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0RC_1LE---_0LE1LF_1RB0LE_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_01 : ~halts (TM_from_str "1RB---_0RC0RB_0RD---_1LE1RF_0LF0LG_1RD1RB_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD---_1RE1LF_0RF0RG_1LD1LB_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_02 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1LG_0RE0LG_1LF1RC_0LF1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1RG_0LE0RG_1RF1LC_0RF1LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5288_03 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1LG_1LE1RE_0LE1RF_1RC---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1RG_1RE1LE_0RE1LF_1LC---_1RB0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5288_04 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1LG_1LE1RF_0LE1RF_1RC---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1RG_1RE1LF_0RE1LF_1LC---_1RB0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1RD0LE_1RF1LE_---1RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LC_1LD0RE_1LF1RE_---1LG_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_06 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LD_1RE1LG_1LF0LB_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1LD0RD_1LE1RG_1RF0RB_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_07 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RA_1RE1RB_1LF0LG_1RB0LE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LA_1LE1LB_1RF0RG_1LB0RE_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_08 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LE1RB_0LE1RD_1LB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RE1LB_0RE1LD_1RB---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_09 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LF_1LE1RG_0LG0RC_0LF1LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1RF_1RE1LG_0RG0LC_0RF1RD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_10 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RE_0LE0RB_1LB1RF_1LB0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LE_0RE0LB_1RB1LF_1RB0LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_11 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RB_1LB1RC_0LF---_1LF1LG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LB_1RB1LC_0RF---_1RF1RG_0LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5288_12 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RC_1LE0RD_0RB---_1LG0LB_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LC_1RE0LD_0LB---_1RG0RB_1RB0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_13 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RC_1LE0RG_1LB0LB_---0LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LC_1RE0LG_1RB0RB_---0RG_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_14 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LB_1RE1LD_1LB0RD_1LG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RB_1LE1RD_1RB0LD_1RG0RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_15 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LD_1RE1LG_1LB0LF_0LC0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RD_1LE1RG_1RB0RF_0RC0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_16 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_1LD1LE_1LB---_0RG0RF_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LF_1RD1RE_1RB---_0LG0LF_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_17 : ~halts (TM_from_str "1RB---_0RC1RB_0LD1LE_0LE---_0LF1LC_1RF0RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0RD1RE_0RE---_0RF1RC_1LF0LG_1RD0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_18 : ~halts (TM_from_str "1RB---_0RC1RF_1LC1LD_1LE---_0RB1LG_0RG0RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RC1RD_1RE---_0LB1RG_0LG0LF_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_19 : ~halts (TM_from_str "1RB---_0RC1RF_1LD---_1LE0LE_1RB0LD_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD---_1RE0RE_1LB0RD_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_20 : ~halts (TM_from_str "1RB---_1LB0RC_0LC1RD_0RE1RB_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0RC1LD_0LE1LB_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_21 : ~halts (TM_from_str "1RB---_1LC---_0LC1LD_1LE0LD_1RF0RB_0RF1RG_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_0RC1RD_1RE0RD_1LF0LB_0LF1LG_0RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_22 : ~halts (TM_from_str "1RB---_1LC---_0LC1RD_1RF0RE_1LD0RF_0RB0RG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_0RC1LD_1LF0LE_1RD0LF_0LB0LG_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_23 : ~halts (TM_from_str "1RB---_1LC---_1LE0RD_1RB1RC_0LF1LC_0LG0RC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_1RE0LD_1LB1LC_0RF1RC_0RG0LC_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5288_24 : ~halts (TM_from_str "1RB---_1LC---_1LF0LD_1RE0LC_1LD0RG_1LD1LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_1RF0RD_1LE0RC_1RD0LG_1RD1RF_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
