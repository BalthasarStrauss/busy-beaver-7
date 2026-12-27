(* CTL7D_5446.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5446) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5446_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LD1LB_0RE0LC_0RG1RF_1RE0RE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RD1RB_0LE0RC_0LG1LF_1LE0LE_1LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5446_01 : ~halts (TM_from_str "1RB---_0LC0RC_0LD1LB_1RE0LE_0RF0LC_1RG0RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0RD1RB_1LE0RE_0LF0RC_1LG0LA_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5446_02 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0RA_0LE1LD_1LF1RF_1RE0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0LD0LA_0RE1RD_1RF1LF_1LE0RG_1LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5446_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RE_0RG1LE_1RA0LF_0LG0LE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LE_0LG1RE_1LA0RF_0RG0RE_0LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RB_0LD0LE_0LF1RA_1RF0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LB_0RD0RE_0RF1LA_1LF0LG_0LC1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_05 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LB_1RE1LB_1LF1LE_0LC0LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RB_1LE1RB_1RF1RE_0RC0RG_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_06 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LC_1RE0RB_1LE1LF_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RC_1LE0LB_1RE1RF_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_07 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_0RE1RC_1LE1LF_1LG0RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD0RB_0LE1LC_1RE1RF_1RG0LF_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_08 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RF_1LA0RG_1LB1LF_1RD0LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0LF_1RA0LG_1RB1RF_1LD0RE_1LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5446_09 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_1RD1LE_1RB0LD_1RA0LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_1LD1RE_1LB0RD_1LA0RF_0LF0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5446_10 : ~halts (TM_from_str "1RB---_0RC1LG_0RD0RA_1LE1RF_1RD0LC_1RE0RA_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD0LA_1RE1LF_1LD0RC_1LE0LA_0RB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5446_11 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RA_0RB0LG_0RF1RG_1RC1RE_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LA_0LB0RG_0LF1LG_1LC1LE_0RD1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_12 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RA_1LE0RF_0RB0LC_1RG1RD_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LA_1RE0LF_0LB0RC_1LG1LD_0RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_13 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_0LB0LA_0RF0RE_1RG1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_0RB0RA_0LF0LE_1LG1LA_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_14 : ~halts (TM_from_str "1RB---_1LC0LB_1RG0LD_1LE0RG_1RF1LA_1LB0RE_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LG0RD_1RE0LG_1LF1RA_1RB0LE_0LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_15 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0RC_1LE0LF_1LG1LA_0RD1RA_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LD0LC_1RE0RF_1RG1RA_0LD1LA_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_16 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_0RC0RF_0RF1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_0LC0LF_0LF1LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_17 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0LD_0RD1RE_1LA0RG_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0RD_0LD1LE_1RA0LG_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_18 : ~halts (TM_from_str "1RB---_1LC0LG_0RD0LB_1RF0LE_1LD0LA_1RG0RD_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LD0RB_1LF0RE_1RD0RA_1LG0LD_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_19 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_0LE0LC_0RF1LD_0RB1RG_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RE0RD_0RE0RC_0LF1RD_0LB1LG_0RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_20 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB0LA_0LD0RF_1RD1RC_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RB0RA_0RD0LF_1LD1LC_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_21 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE1LF_0RA1RE_0LC0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RC_0LE1RF_0LA1LE_0RC0RG_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5446_22 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RD1RE_1RF1LC_0RG1RB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LD1LE_1LF1RC_0LG1LB_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_23 : ~halts (TM_from_str "1RB---_1LC1RD_1LB1LD_1RE0RF_1RA0LB_0RG0LC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RB1RD_1LE0LF_1LA0RB_0LG0RC_0LE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5446_24 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_0RE0LF_1RA1RF_1RA0LG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG1RD_0LE0RF_1LA1LF_1LA0RG_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
