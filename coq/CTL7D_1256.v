(* CTL7D_1256.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1256) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_00 : ~halts (TM_from_str "1RB---_0LC0RF_1RA1LD_0LE0RC_0RA1LB_1RG0LB_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LA1RD_0RE0LC_0LA1RB_1LG0RB_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_01 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1LB_1RE0LC_0RD1RF_1LC0RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0RD1RB_1LE0RC_0LD1LF_1RC0LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_0LE1LE_1LF0LB_0LG0LD_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_0RE1RE_1RF0RB_0RG0RD_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_03 : ~halts (TM_from_str "1RB---_0LC1RC_0RD1RD_1LE0RB_1LF1LC_1LG0LE_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_0LD1LD_1RE0LB_1RF1RC_1RG0RE_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1256_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LC0RB_0LE1RE_0RF1LE_0LG1RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RC0LB_0RE1LE_0LF1RE_0RG1LG_1LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1256_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_1LE0RA_1LG0LF_0LD0LA_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_1RE0LA_1RG0RF_0RD0RA_1RB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_06 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0LA_1LE1LB_1LF0LD_0LA0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0RA_1RE1RB_1RF0RD_0RA0LG_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_07 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RG_1LE0RC_1RD0LF_1RA0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LG_1RE0LC_1LD0RF_1LA0RG_1LF0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_08 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RA_1LE0LD_0RG0LF_1LD0RF_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD1LA_1RE0RD_0LG0RF_1RD0LF_1LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_09 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1RE0RE_0LB1LA_1LG0LB_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RG_1LE0LE_0RB1RA_1RG0RB_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1256_10 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1LD_0LB1RE_0RF0RC_1RD0RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LD1RD_0RB1LE_0LF0LC_1LD0LG_0RA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_11 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE1LE_1LB1RF_0RG0RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE1RE_1RB1LF_0LG0LC_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_12 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LB_1LC1LE_0RA1RE_0LC1LG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD1RB_1RC1RE_0LA1LE_0RC1RG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LC1LD_1RB0LG_1RA0RF_0RE0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RC1RD_1LB0RG_1LA0LF_0LE0LB_0RG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_14 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB1LF_0RD0RF_0LG0LA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB1RF_0LD0LF_0RG0RA_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_15 : ~halts (TM_from_str "1RB---_1LC0RF_0LC1LD_1LE1RD_1LA1LG_1RC0RB_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RC1RD_1RE1LD_1RA1RG_1LC0LB_1RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_16 : ~halts (TM_from_str "1RB---_1LC0RF_0LF1LD_1LE1RD_1RC0LE_0RA0RG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RF1RD_1RE1LD_1LC0RE_0LA0LG_1RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_17 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_1LF1RA_1RG1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_1RF1LA_1LG1LG_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_18 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LC_1RF0RC_1RG0RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_1RC0RC_1LF0LC_1LG0LA_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_19 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_1RB1RA_1RG1RD_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_1LB1LA_1LG1LD_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_20 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_0LE0RB_1RF0LC_1RE0LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_0RE0LB_1LF0RC_1LE0RG_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_21 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LB_1LE0LC_0RF0LD_0RA1LA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RB_1RE0RC_0LF0RD_0LA1RA_1LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_22 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_1LG0RE_1LF0RC_0LG0RA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE1LD_1RG0LE_1RF0LC_0RG0LA_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_23 : ~halts (TM_from_str "1RB---_1LC1LB_0RD0LD_1RE0LF_0LB0RG_1RC0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LD0RD_1LE0RF_0RB0LG_1LC0RE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1256_24 : ~halts (TM_from_str "1RB---_1LC1LB_1RF0LD_1LE0LG_1LA1LE_1LA0RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LF0RD_1RE0RG_1RA1RE_1RA0LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
