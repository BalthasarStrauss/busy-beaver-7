(* CTL7D_6041.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6041) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RD0LD_1LE0RE_1LF0LB_1RG1LA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LD0RD_1RE0LE_1RF0RB_1LG1RA_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_01 : ~halts (TM_from_str "1RB---_0LC1RD_0RG0LD_1RE1LC_1RF1RD_1RC0LF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0LG0RD_1LE1RC_1LF1LD_1LC0RF_1RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_02 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RG_1LE0LA_0LF1LF_1LB1RG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LG_1RE0RA_0RF1RF_1RB1LG_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6041_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RG_0LG1LE_0RE1LF_0RF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LG_0RG1RE_0LE1RF_0LF0LG_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE0LA_1RA1LF_1LB0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LF_0RE0RA_1LA1RF_1RB0LG_1LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RB_1LB0RF_0LD0LC_0LB1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LB_1RB0LF_0RD0RC_0RB1LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_06 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LE_0LE0RG_0LD1RA_0LC1RF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RE_0RE0LG_0RD1LA_0RC1LF_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_07 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RA_0LE0RG_0LD1RF_0LC1LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LA_0RE0LG_0RD1LF_0RC1RE_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_08 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RB_1LD1LE_0LE1RA_1LB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LB_1RD1RE_0RE1LA_1RB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_09 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0LF_1LD1RE_1RG1LC_1RB0LE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0RF_1RD1LE_1LG1RC_1LB0RE_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_10 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RC_1RE0LB_1LB0LA_0RE0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LC_1LE0RB_1RB0RA_0LE0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0RE0LG_0RF0LD_1RA1RF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0LE0RG_0LF0RD_1LA1LF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_12 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_0LE0LA_0RG0LF_1LE1LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LB_0RE0RA_0LG0RF_1RE1RD_0RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_13 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1LD_1RE0LF_1LD1RB_0RA0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD1RD_1LE0RF_1RD1LB_0LA0RG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_14 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1LD_1LE1LB_1RC0RF_0RG1RF_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1RD_1RE1RB_1LC0LF_0LG1LF_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_15 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_1RA0RA_1LF0RB_0LG0LA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_1LA0LA_1RF0LB_0RG0RA_1RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_16 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE1LF_0RA1RE_1RC0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RC_0LE1RF_0LA1LE_1LC0RG_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_17 : ~halts (TM_from_str "1RB---_1LC1LF_1RG0LD_0RD1RE_1LB0RG_0LA0LC_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LG0RD_0LD1LE_1RB0LG_0RA0RC_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_18 : ~halts (TM_from_str "1RB---_1LC1RB_0LF0RD_1RA1RE_0RB0RA_0LG0LC_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RF0LD_1LA1LE_0LB0LA_0RG0RC_1LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_19 : ~halts (TM_from_str "1RB---_1LC1RG_1RF1LD_0RE0LE_1RA0LF_0RA0LC_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LF1RD_0LE0RE_1LA0RF_0LA0RC_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_20 : ~halts (TM_from_str "1RB---_1LC1RG_1RF1LD_0RE0LE_1RA0LF_0RA0LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LF1RD_0LE0RE_1LA0RF_0LA0RC_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6041_21 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0LC_1RE0LC_1RG0RA_0RD0RF_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0RC_1LE0RC_1LG0LA_0LD0LF_1LC0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_22 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1LC_0RE0RG_1LE1LF_1RC0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD1RC_0LE0LG_1RE1RF_1LC0RF_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_23 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0LG_1RE0LA_1LF0LC_1LD0LE_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0LD0RG_1LE0RA_1RF0RC_1RD0RE_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6041_24 : ~halts (TM_from_str "1RB---_1RC0RE_1LC0LD_0LD1RA_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RC0RD_0RD1LA_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
