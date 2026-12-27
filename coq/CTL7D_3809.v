(* CTL7D_3809.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3809) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_00 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LC_0RE1RA_1RF0LB_1RG0RB_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RC_0LE1LA_1LF0RB_1LG0LB_1RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_01 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LB1LG_0RF0RE_1LA0RC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LE0RD_1RB1RG_0LF0LE_1RA0LC_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_02 : ~halts (TM_from_str "1RB---_0LC1LF_0RE1RD_1RC0RC_1LA0LF_1LB0LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_0LE1LD_1LC0LC_1RA0RF_1RB0RG_1LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_03 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0LD_0RE1LE_1LA0RF_1RG1LB_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LD0RD_0LE1RE_1RA0LF_1LG1RB_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_04 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1RD_1LD0LB_1RA0RG_1LC0RC_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LE1LD_1RD0RB_1LA0LG_1RC0LC_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_05 : ~halts (TM_from_str "1RB---_0LC1RB_1RD1LC_0RG1LE_---0LF_0RB0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_1LD1RC_0LG1RE_---0RF_0LB0RD_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3809_06 : ~halts (TM_from_str "1RB---_0LC1RC_0LE0LD_0RE1LB_1RF0LF_1LC0RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_0RE0RD_0LE1RB_1LF0RF_1RC0LG_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_07 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RD_1RE1RF_1LB1LE_0RA1RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LD_1LE1LF_1RB1RE_0LA1LG_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_08 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE0LC_1LF0RD_0RG1RF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_1LE0RC_1RF0LD_0LG1LF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_1RE0LC_1RF0RD_1RC0LB_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_1LE0RC_1LF0LD_1LC0RB_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3809_10 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RB_1LF1LG_1RD0LC_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LB_1RF1RG_1LD0RC_1RE0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_11 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RF_0LG0RB_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LF_0RG0LB_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_12 : ~halts (TM_from_str "1RB---_0RC0LF_1LB1RD_1LE1RE_0RG1LC_0LB0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RB1LD_1RE1LE_0LG1RC_0RB0RE_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3809_13 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RE_0LE0LG_0RA1RF_1LG0RD_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LE_0RE0RG_0LA1LF_1RG0LD_0RD1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_14 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RG_1RE0LD_1LF1RC_0LB1LF_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LG_1LE0RD_1RF1LC_0RB1RF_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_15 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_1RE1LB_1LF1RD_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RG_1LE1RB_1RF1LD_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_16 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RE_1LE0RB_1LF0LD_0RF0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LE_1RE0LB_1RF0RD_0LF0RG_1RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_17 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LG_1LB0RB_0LF0LB_1LG0LC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RG_1RB0LB_0RF0RB_1RG0RC_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_18 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LC_1LE0RF_0LF0LE_1LC1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RC_1RE0LF_0RF0RE_1RC1LG_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3809_19 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RE_1LE0RG_1RC0LF_1LE0LG_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LE_1RE0LG_1LC0RF_1RE0RG_1RF1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_20 : ~halts (TM_from_str "1RB---_0RC1RB_1LC0LD_1LE1RG_1RB1LF_1RD0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RC0RD_1RE1LG_1LB1RF_1LD0RE_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_21 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RE_1LE0LF_0LA0LF_1RA1LG_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LE_1RE0RF_0RA0RF_1LA1RG_1RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_22 : ~halts (TM_from_str "1RB---_0RC1RD_1LB1LA_1LE1RA_1RG0LF_1RE0LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RB1RA_1RE1LA_1LG0RF_1LE0RE_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3809_23 : ~halts (TM_from_str "1RB---_0RC1RD_1LC1RB_1LE1RC_0LA1LF_1LE1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RC1LB_1RE1LC_0RA1RF_1RE1RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3809_24 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1LE_0LC0LE_1RF0LF_0LG0RB_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1RE_0RC0RE_1LF0RF_0RG0LB_0RA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
