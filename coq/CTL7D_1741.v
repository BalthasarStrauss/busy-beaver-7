(* CTL7D_1741.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1741) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1741_00 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1RB_1RE0LF_0RF1RA_0LG0LG_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD1LB_1LE0RF_0LF1LA_0RG0RG_1RD1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1741_01 : ~halts (TM_from_str "1RB---_1LB0LC_1RA0RD_1RE0RG_1RC1LF_1LG0LF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LA0LD_1LE0LG_1LC1RF_1RG0RF_1RE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_02 : ~halts (TM_from_str "1RB---_1LB0RC_0LD1RD_0RE0LE_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0RD1LD_0LE0RE_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_03 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_1LB0RG_1RF0RC_0RA0LC_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE0RD_1RB0LG_1LF0LC_0LA0RC_1LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_04 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_1LB0RE_1RD1RF_1LG1LD_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE1RA_1RB0LE_1LD1LF_1RG1RD_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1741_05 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0LC_1RE1RA_0RD1LF_0LE0LF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RD0RC_1LE1LA_0LD1RF_0RE0RF_1LD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_06 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_1RF0RD_1RG0RE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_1LF0LD_1LG0LE_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_07 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1RA1LF_0LF1RB_1RF0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LE0RD_1LA1RF_0RF1LB_1LF0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_08 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1LB_1RE0LC_0RD1RF_1LF0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RD1RB_1LE0RC_0LD1LF_1RF0LG_1LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_09 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC1LC_1RF0RG_0RG1RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RE0RD_1RC1RC_1LF0LG_0LG1LA_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1RD_1RG1LE_1RC0LE_1RA0LF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF1LD_1LG1RE_1LC0RE_1LA0RF_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RD1LE_1LC0LF_0RG1RA_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_1LD1RE_1RC0RF_0LG1LA_0RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RB_1RF0LG_0RA1RB_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LB_1LF0RG_0LA1LB_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_13 : ~halts (TM_from_str "1RB---_1LC0RF_0RD1LD_1LE0LB_0LF0LG_0RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LD1RD_1RE0RB_0RF0RG_0LA0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_14 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1LE0LE_0LF0LG_1LC1RB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1RE0RE_0RF0RG_1RC1LB_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LE0LB_0LF0LG_0RA0LF_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1RE0RB_0RF0RG_0LA0RF_0RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_16 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_0LE0RB_1RF0LC_1RE1LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_0RE0LB_1LF0RC_1LE1RC_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_17 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LC_0LE0LC_1RF1LE_1RA0LD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RC_0RE0RC_1LF1RE_1LA0RD_1LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_18 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_1RE1LD_1RF1LG_1RA0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_1LE1RD_1LF1RG_1LA0LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1741_19 : ~halts (TM_from_str "1RB---_1LC0RG_1RB0RD_1RC1RE_1LF0RB_1LG0LF_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LB0LD_1LC1LE_1RF0LB_1RG0RF_1RA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1741_20 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0LD_0LB1RG_0LF1LB_1LA0RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RE0RD_0RB1LG_0RF1RB_1RA0LG_0LD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1741_21 : ~halts (TM_from_str "1RB---_1LC1LD_1LE1RD_0LB1LB_0RF0LB_0RG1RF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RE1LD_0RB1RB_0LF0RB_0LG1LF_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_22 : ~halts (TM_from_str "1RB---_1LC1LD_1RG1LA_1LE1RE_0LB0RF_0RD0LD_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LG1RA_1RE1LE_0RB0LF_0LD0RD_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_23 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_0RC1LE_---0LF_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_0LC1RE_---0RF_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1741_24 : ~halts (TM_from_str "1RB---_1LC1RB_0LG1LD_1LE1LE_1RF0LC_0RA1RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG1RD_1RE1RE_1LF0RC_0LA1LF_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
