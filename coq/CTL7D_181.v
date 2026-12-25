(* CTL7D_181.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 181) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RF_1LE0LD_1RB0LC_0RG1RA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LF_1RE0RD_1LB0RC_0LG1LA_1LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_181_01 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_1RE0LD_1LB0RA_0LB1LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_1LE0RD_1RB0LA_0RB1RG_1LD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_181_02 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_1RE0LD_1LB0RA_0LB1LG_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_1LE0RD_1RB0LA_0RB1RG_1LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_181_03 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_1RE0LD_1LB0RA_0LB1LG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_1LE0RD_1RB0LA_0RB1RG_1LD1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RE_1LE0RA_1RC0LF_1LE0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LE_1RE0LA_1LC0RF_1RE0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_05 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_1RE0RB_0LC1RA_1LB0LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_1LE0LB_0RC1LA_1RB0RG_0RD0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_1RE1RB_1LB0RA_0RE0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_1LE1LB_1RB0LA_0LE0RG_1RB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_1RE1RB_1LB0RA_0RG0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_1LE1LB_1RB0LA_0LG0RG_1RB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LC_1RE1RB_1LB0RA_1RA0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RC_1LE1LB_1RB0LA_1LA0RG_1RB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_1RE1RA_1LB0RE_0LB0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_1LE1LA_1RB0LE_0RB0RG_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_10 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1RF_1LE1LB_1LB1RC_0RA1RC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1LF_1RE1RB_1RB1LC_0LA1LC_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_11 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1RF_1LE1RF_1LB1RC_0RA1RC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1LF_1RE1LF_1RB1LC_0LA1LC_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_181_12 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RA_0RE0LG_1RG1RF_1RC0LF_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LA_0LE0RG_1LG1LF_1LC0RF_0RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RG_0LE0LC_0RG1LF_1LE1LB_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LG_0RE0RC_0LG1RF_1RE1RB_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_14 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RA_0LE0LC_1RF0LF_0RG0LE_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LA_0RE0RC_1LF0RF_0LG0RE_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_15 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LE_1RE0LF_1LC1LB_1RG1RA_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RE_1LE0RF_1RC1RB_1LG1LA_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_16 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LE_1RE0RF_1LC1LB_0LA0RE_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RE_1LE0LF_1RC1RB_0RA0LE_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_17 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_0RE0LE_1RF0RA_1LG1LB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_0LE0RE_1LF0LA_1RG1RB_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_18 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_0RE0LE_1RF0RA_1LG1LB_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_0LE0RE_1LF0LA_1RG1RB_0RC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_19 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_0RE1RB_1LF0RC_1LC1LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_0LE1LB_1RF0LC_1RC1RB_1LA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_20 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_1RE1RB_1LE0LF_1LC1LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_1LE1LB_1RE0RF_1RC1RB_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_21 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RA_1LE0RE_0LB0LF_1LB0LD_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LA_1RE0LE_0RB0RF_1RB0RD_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_22 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RG_1RE0LE_1LF1RF_0LD0RC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LG_1LE0RE_1RF1LF_0RD0LC_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_181_23 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0LB_0LF1LD_1LA1LB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LG_0RE0RB_0RF1RD_1RA1RB_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_181_24 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE1RE_1RB0LF_1LE0RC_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LG_0RE1LE_1LB0RF_1RE0LC_1LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
