(* CTL7D_4544.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4544) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LA0LB_1RE1LF_1LB0RG_0LF1LB_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RA0RB_1LE1RF_1RB0LG_0RF1RB_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_01 : ~halts (TM_from_str "1RB---_0LC1RE_0RF0RD_1LA0LD_1LE0RF_0RB1LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LF0LD_1RA0RD_1RE0LF_0LB1RG_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0LF_0LD1LE_1LF0LE_1LA1RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0RF_0RD1RE_1RF0RE_1RA1LG_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_03 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RC_1LD0LE_1LF0RA_0LG1LE_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LC_1RD0RE_1RF0LA_0RG1RE_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_04 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0LD_1RE1LE_1RF0LC_1RG1RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD0RD_1LE1RE_1LF0RC_1LG1LB_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_05 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1RD_1LE0LC_1LG1RF_0RF0RD_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1LD_1RE0RC_1RG1LF_0LF0LD_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_06 : ~halts (TM_from_str "1RB---_1LC0LF_0LB1RD_0RD1RE_1LB0RD_1RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RB1LD_0LD1LE_1RB0LD_1LC1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_07 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1RD_0RD0LE_0RG1LF_1LA1RD_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE1LD_0LD0RE_0LG1RF_1RA1LD_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA1LF_1LD1LB_0LG0RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_1LA1RF_1RD1RB_0RG0LG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4544_09 : ~halts (TM_from_str "1RB---_1LC0RG_0LE0LD_0RE0LC_1RF1LC_0RB1LE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE0RD_0LE0RC_1LF1RC_0LB1RE_1LB1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_10 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LD_1LE0RB_0LF0LG_1LA0LF_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0RD_1RE0LB_0RF0RG_1RA0RF_0RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_11 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1RB_0LE0RB_1LF0RE_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1LB_0RE0LB_1RF0LE_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_12 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_1RA0LF_1LD0RB_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE0RD_1LA0RF_1RD0LB_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_13 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0RD_1LF1LA_0LC0RB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE0LD_1RF1RA_0RC0LB_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_14 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LB_0LE1LG_1LE0LF_0LA1LF_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0RB_0RE1RG_1RE0RF_0RA1RF_1LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_15 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LB_1LE0LD_0LA0LG_1RF1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RB_1RE0RD_0RA0RG_1LF1LB_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0RB0LE_0LE1LF_0LA0LF_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0LB0RE_0RE1RF_0RA0RF_1RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_17 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_0LE0RB_0LF1LF_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_0RE0LB_0RF1RF_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_18 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LD0LD_0RE---_0LF1LA_1RE1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RD0RD_0LE---_0RF1RA_1LE1LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_19 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LA0LD_1RE---_0RE0RB_1RG1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RA0RD_1LE---_0LE0LB_1LG1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_20 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LF0LD_1RE1LG_0RE1RC_0RC1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RF0RD_1LE1RG_0LE1LC_0LC1RA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_21 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RB0LD_1RE---_0RE1RF_1LB0LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LB0RD_1LE---_0LE1LF_1RB0RC_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_22 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RF0LD_1RE---_0RE0RB_---1LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LF0RD_1LE---_0LE0LB_---1RG_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4544_23 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LF0LD_1RE---_0RE1LF_0LC1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0RF0RD_1LE---_0LE1RF_0RC1RA_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4544_24 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_1RE1LA_1LD0RF_0RF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_1LE1RA_1RD0LF_0LF0LG_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
