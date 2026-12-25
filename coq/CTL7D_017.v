(* CTL7D_017.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 17) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_00 : ~halts (TM_from_str "1RB---_0LB0RC_0RD1LA_1LE1RG_0LF0LC_1RC0LD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_0LD1RA_1RE1LG_0RF0RC_1LC0RD_1RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RE_0LE1RA_1RG1LF_1LE0LC_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0LE_0RE1LA_1LG1RF_1RE0RC_0RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_02 : ~halts (TM_from_str "1RB---_0LC0LA_0LD1LB_1LE1LC_1RF0LE_0RG0RE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RA_0RD1RB_1RE1RC_1LF0RE_0LG0LE_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_017_03 : ~halts (TM_from_str "1RB---_0LC0LB_1RC0RD_1LE1RD_0LF1RC_1LA0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LC0LD_1RE1LD_0RF1LC_1RA0RG_1LB1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_017_04 : ~halts (TM_from_str "1RB---_0LC0LC_0LE1RD_1LB1RG_0LF0RF_1RC0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_0RE1LD_1RB1LG_0RF0LF_1LC0RG_0LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_05 : ~halts (TM_from_str "1RB---_0LC0LD_1RA0RD_1RE1LD_0RF1RC_1RG0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LA0LD_1LE1RD_0LF1LC_1LG0RG_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_06 : ~halts (TM_from_str "1RB---_0LC0LE_1RA1LD_1LE1LF_1RC0RF_0RG0LD_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LA1RD_1RE1RF_1LC0LF_0LG0RD_0RG1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_07 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_1RC1RF_0LF0LE_1RA0RB_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_1LC1LF_0RF0RE_1LA0LB_0RC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_08 : ~halts (TM_from_str "1RB---_0LC0RA_0LD1RD_1RE0LG_0RF0LB_1LC0RC_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_0RD1LD_1LE0RG_0LF0RB_1RC0LC_1RD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_09 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_0RF0LE_1LB0LA_0RG1RD_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_0LF0RE_1RB0RA_0LG1LD_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_10 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_1RA0LG_1RF0RC_1RD0RE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0RD1RC_1LA0RG_1LF0LC_1LD0LE_1RE1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_017_11 : ~halts (TM_from_str "1RB---_0LC0RE_0RF1LD_1LE1RB_1LB1RF_1RG0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LF1RD_1RE1LB_1RB1LF_1LG0RF_1LA0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_12 : ~halts (TM_from_str "1RB---_0LC0RE_1LA1RD_0RC0LG_1LF0RC_0LD1LB_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RA1LD_0LC0RG_1RF0LC_0RD1RB_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_13 : ~halts (TM_from_str "1RB---_0LC0RE_1RD1LB_1RD0RA_1RF0LF_0LG0LB_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LD1RB_1LD0LA_1LF0RF_0RG0RB_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_14 : ~halts (TM_from_str "1RB---_0LC0RF_1RD0RB_1LE1RA_1RC0LF_0LD0RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LD0LB_1RE1LA_1LC0RF_0RD0LG_1RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_15 : ~halts (TM_from_str "1RB---_0LC1LC_0LD0LB_1RE0RA_1RF1RE_0RG1RD_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_0RD0RB_1LE0LA_1LF1LE_0LG1LD_1RB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_16 : ~halts (TM_from_str "1RB---_0LC1LF_1RE0LD_1LC1LB_1RG0RF_1RC0RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LE0RD_1RC1RB_1LG0LF_1LC0LD_1LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_017_17 : ~halts (TM_from_str "1RB---_0LC1RD_0LG1LD_1RE0RB_0RG1LF_1LC0RE_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0RG1RD_1LE0LB_0LG1RF_1RC0LE_0LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_017_18 : ~halts (TM_from_str "1RB---_0LC1RD_1LA0LC_1LE1RG_0LE0LF_0LF1LC_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RA0RC_1RE1LG_0RE0RF_0RF1RC_0LG0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_19 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA0LF_0LF0RC_0LD1LG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RC_1LA0RF_0RF0LC_0RD1RG_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_20 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA0LF_0LF0RC_0RB1LG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RC_1LA0RF_0RF0LC_0LB1RG_0RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_21 : ~halts (TM_from_str "1RB---_0LC1RG_1LF0LD_0RE0RG_0LC1RA_0LG1LC_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RF0RD_0LE0LG_0RC1LA_0RG1RC_1LD0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_22 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_0RE0LC_1RE1LF_1LE1LB_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_0LE0RC_1LE1RF_1RE1RB_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_23 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LC_1LB1LF_1LE1RD_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RC_1RB1RF_1RE1LD_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_017_24 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1LG_1LE0LF_0LB0LD_1LC0RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1RG_1RE0RF_0RB0RD_1RC0LA_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
