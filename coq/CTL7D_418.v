(* CTL7D_418.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 418) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_00 : ~halts (TM_from_str "1RB---_0RC1RA_0RD0RA_1RE0LF_1LF0LE_0LG0LE_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0LD0LA_1LE0RF_1RF0RE_0RG0RE_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_01 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RF_0LE1LE_0LF0LD_1RG0RG_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LF_0RE1RE_0RF0RD_1LG0LG_0RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_02 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LC_1LE0RF_0LF0LE_1LC1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RC_1RE0LF_0RF0RE_1RC1LG_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_418_03 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1RE0RG_0LF0RB_1LC1RF_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1LE0LG_0RF0LB_1RC1LF_0LD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_04 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_0RE0LB_1LE1RF_1RG0LC_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_0LE0RB_1RE1LF_1LG0RC_1LD1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_05 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RB_1RE0RD_1RF0LC_1LG0LF_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LB_1LE0LD_1LF0RC_1RG0RF_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_0LE0LC_1LF1LD_1LA0LD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LG_0RE0RC_1RF1RD_1RA0RD_1LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_07 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RA_0RE0LC_1RF1LE_1LG0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0LA_0LE0RC_1LF1RE_1RG0RG_0RB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_08 : ~halts (TM_from_str "1RB---_0RC1RD_0LD1RB_0RE1LF_1RC0LF_1LE0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0RD1LB_0LE1RF_1LC0RF_1RE0RG_1RE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_09 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RA_1LE1RG_1RF1LF_1RB0LE_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LA_1RE1LG_1LF1RF_1LB0RE_1LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_10 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RB_1RE0RG_1RF0LF_1RG0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LB_1LE0LG_1LF0RF_1LG0RE_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_11 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RG_0LE0LD_0RF0LC_1RF0RA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LG_0RE0RD_0LF0RC_1LF0LA_0RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_12 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RD_1LE0RE_0LA0LF_1RA1LG_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LD_1RE0LE_0RA0RF_1LA1RG_1RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_13 : ~halts (TM_from_str "1RB---_0RC1RD_1RD1LE_1LE0LE_1RF0LD_1RG0RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD1RE_1RE0RE_1LF0RD_1LG0LE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_14 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0LF_1RE1RC_1LF0RE_0LC1LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0RF_1LE1LC_1RF0LE_0RC1RG_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_15 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RE_0LE0LG_1LF1RA_1RC0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LE_0RE0RG_1RF1LA_1LC0RG_1LF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_16 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LF_1LD0LE_1LF1RA_0RG0LC_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RF_1RD0RE_1RF1LA_0LG0RC_0RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_17 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1RF_1LE0RF_1RA0LE_1RD1LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD1LF_1RE0LF_1LA0RE_1LD1RG_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_18 : ~halts (TM_from_str "1RB---_0RC1RF_0RD1RA_0RE0LA_1LF1RB_0LG0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD1LA_0LE0RA_1RF1LB_0RG0RF_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_418_19 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RA_0RE0LG_1RF1RF_1RC0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LA_0LE0RG_1LF1LF_1LC0RF_0RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_20 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RE_1LE0LG_1RC1LA_1RC0LC_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LE_1RE0RG_1LC1RA_1LC0RC_0RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_21 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RB_1LE1LG_0LA1LD_0RG0LC_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LB_1RE1RG_0RA1RD_0LG0RC_0RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_418_22 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RG_1LE0LE_1RB1LD_0RA1LE_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LG_1RE0RE_1LB1RD_0LA1RE_0RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_418_23 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LC_1LE1LC_1LA1LF_0LD0RD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RC_1RE1RC_1RA1RF_0RD0LD_1LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_418_24 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0LC_0RE0LF_0RB1RE_0LA0LG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1RD0RC_0LE0RF_0LB1LE_0RA0RG_1LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
