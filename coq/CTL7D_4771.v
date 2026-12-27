(* CTL7D_4771.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4771) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_00 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0LD_0RE0LC_0LB0LE_1RG0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LF0RD_0LE0RC_0RB0RE_1LG0LC_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_01 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RE0LG_1RG1RF_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LE0RG_1LG1LF_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0LE1LA_0RA1RB_1LB0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0RE1RA_0LA1LB_1RB0LG_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4771_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE0RA_1LC0LE_0LG1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE0LA_1RC0RE_0RG1LG_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_04 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1RE0LG_0LF0LE_1RF1RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1LE0RG_0RF0RE_1LF1LA_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_1RE0LC_1RF0RD_0RB0RA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_1LE0RC_1LF0LD_0LB0LA_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1RC_1LE1LB_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1LC_1RE1RB_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4771_07 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LB_1RB0RC_1LF0RC_1RG0LA_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RB_1LB0LC_1RF0LC_1LG0RA_0LE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4771_08 : ~halts (TM_from_str "1RB---_1LC1RC_1LA0RD_1LG1LE_0LF1RE_1RD0RF_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RA0LD_1RG1RE_0RF1LE_1LD0LF_1RC0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_09 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0LB_0RE0LC_0LE1RF_1RG0RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RD0RB_0LE0RC_0RE1LF_1LG0LC_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_10 : ~halts (TM_from_str "1RB---_1LC1RD_1RC0LB_0RE1RG_1RB1LF_1RF0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LC0RB_0LE1LG_1LB1RF_1LF0RE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LA1LD_0LE0LC_1RA0LE_0RG1RF_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RA1RD_0RE0RC_1LA0RE_0LG1LF_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_12 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1LE0LF_1RF1RD_1RB0RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1RE0RF_1LF1LD_1LB0LG_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_13 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LC_1RB0RD_0RG0LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RD_1LE0RC_1LB0LD_0LG0RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_14 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LC_1RB0RD_0RG1RB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RD_1LE0RC_1LB0LD_0LG1LB_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_15 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_1RE0LC_0LF0RD_1LD1RA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE0RD_1LE0RC_0RF0LD_1RD1LA_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_16 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_1RF0LC_1RF0RB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_1LF0RC_1LF0LB_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_17 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1RE0LC_0LF0RD_1LD1RA_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1LE0RC_0RF0LD_1RD1LA_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_18 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RA_0RE1RB_1LF1RG_0LF1RE_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LA_0LE1LB_1RF1LG_0RF1LE_1RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_19 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1LA0RC_1LF1LE_1RG1LA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LB_1RA0LC_1RF1RE_1LG1RA_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_20 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RF_1LE0LD_1LB1LG_0LA0RB_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LF_1RE0RD_1RB1RG_0RA0LB_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_21 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LE0LD_0RF0LF_1LG0LF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RE0RD_0LF0RF_1RG0RF_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_22 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LE_1RB0LD_1RG1RC_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0RE_1LB0RD_1LG1LC_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4771_23 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LD_0RE0LG_1LE0LF_1LC0LA_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0RD_0LE0RG_1RE0RF_1RC0RA_0LA1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4771_24 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_0LE1LE_1RF0LD_1RA0LE_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LG_0RE1RE_1LF0RD_1LA0RE_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
