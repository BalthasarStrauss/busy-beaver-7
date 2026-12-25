(* CTL7D_188.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 188) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_00 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_0LE1RG_0LB1LE_0LC0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RE_0RE1LG_0RB1RE_0RC0LG_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_01 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LF_0RE0RA_1LF0RF_1LG1LC_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RF_0LE0LA_1RF0LF_1RG1RC_0RC0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_02 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE0LC_0LF0LE_0RA0LG_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE0RC_0RF0RE_0LA0RG_1RE1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_03 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE0LG_0LF0LE_0RA0LD_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE0RG_0RF0RE_0LA0RD_0LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_04 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE0LG_0LF0LE_0RA0LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE0RG_0RF0RE_0LA0RD_0LD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_05 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RE_1LE0LG_0LF0LE_0RA0LD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LE_1RE0RG_0RF0RE_0LA0RD_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_06 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LD_1LE1RA_1RB1LF_1LE0LE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0RD_1RE1LA_1LB1RF_1RE0RE_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_07 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LE_1LE0LC_0LF1LE_0RA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RE_1RE0RC_0RF1RE_0LA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_08 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_1LE1LC_0LG0LF_1LA1LB_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LG_1RE1RC_0RG0RF_1RA1RB_1LB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_09 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LD_1RG0LF_1LD0RA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0RD_1LG0RF_1RD0LA_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_10 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LC_1RE0LG_1LF0RD_1LC1LF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RC_1LE0RG_1RF0LD_1RC1RF_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_188_11 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LE_1RE1LE_1LC1RF_1LG0RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RE_1LE1RE_1RC1LF_1RG0LA_0LB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_12 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RA_1LE0LC_0RB0LF_0LE0LD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LA_1RE0RC_0LB0RF_0RE0RD_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_13 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RC_0LE0RE_1RF1LF_0LG0LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LC_0RE0LE_1LF1RF_0RG0RD_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_188_14 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1RF_0LE0RE_1RC0LG_1LB1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_0RD1LF_0RE0LE_1LC0RG_1RB1LG_0LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_15 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LB_1LE0LG_1RF1RG_1RE0RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD0RB_1RE0RG_1LF1LG_1LE0LF_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_16 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LB_1LE1LB_1RF1RG_1RE0RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD0RB_1RE1RB_1LF1LG_1LE0LF_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_17 : ~halts (TM_from_str "1RB---_1LB0RC_0LD1LC_1RE1LG_1RF0LC_1RA0RB_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0RD1RC_1LE1RG_1LF0RC_1LA0LB_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_18 : ~halts (TM_from_str "1RB---_1LB0RC_0LD1LC_1RE1LG_1RF0LC_1RA0RB_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0RD1RC_1LE1RG_1LF0RC_1LA0LB_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_19 : ~halts (TM_from_str "1RB---_1LB0RC_1LF1RD_1RE0LE_0LB1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1RF1LD_1LE0RE_0RB1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_20 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0LD_1RE1LA_0RF1RF_1LG0RE_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0RD0RD_1LE1RA_0LF1LF_1RG0LE_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_21 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LD_1RE1LA_0RF1RF_1LG0RE_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0LD0RD_1LE1RA_0LF1LF_1RG0LE_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_22 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0RD_1RE1LD_1LF1RC_1LG0LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LD0LD_1LE1RD_1RF1LC_1RG0RF_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_23 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0RE_1RC0LE_0RA0LF_0LD1LG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LD0LE_1LC0RE_0LA0RF_0RD1RG_1LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_188_24 : ~halts (TM_from_str "1RB---_1LB1RC_0RB0LD_1LA0LE_0RD1LF_1RG0LF_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LB0RD_1RA0RE_0LD1RF_1LG0RF_0LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
