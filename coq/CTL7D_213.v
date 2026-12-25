(* CTL7D_213.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 213) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_0LB0LE_0RA0LD_1RB0LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_0RB0RE_0LA0RD_1LB0RG_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_0LB0LE_0RF0LD_1RB0LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_0RB0RE_0LF0RD_1LB0RG_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_0LB0LE_1RD0LD_1RB0LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_0RB0RE_1LD0RD_1LB0RG_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_213_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0RE1LD_1RA0LF_0LG0RD_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0LE1RD_1LA0RF_0RG0LD_0LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LG_1LE0LE_0LF0LC_1RE0RA_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RG_1RE0RE_0RF0RC_1LE0LA_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_05 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LC_1LE1RA_1RG0LF_1RE0LE_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RC_1RE1LA_1LG0RF_1LE0RE_1RC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_06 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0RE1LF_1LC1RA_1RB0LC_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RG_0LE1RF_1RC1LA_1LB0RC_1RF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_07 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_1LE0RE_1LF0LF_1RG0LE_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LA_1RE0LE_1RF0RF_1LG0RE_0RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_08 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RB_1LE0RG_0RF1LE_0LG0LF_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LB_1RE0LG_0LF1RE_0RG0RF_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_09 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RG_1LE0LD_1LB0LF_1RB0LD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LG_1RE0RD_1RB0RF_1LB0RD_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_10 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RG_1LE0LF_0LB1LE_0RA0LG_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LG_1RE0RF_0RB1RE_0LA0RG_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_11 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RA_0LE0LD_1RG1LF_1LD0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD1LA_0RE0RD_1LG1RF_1RD0RF_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_12 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RE_0LE1LD_1RA1LF_1RG0LF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD1LE_0RE1RD_1LA1RF_1LG0RF_1LB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_13 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RE_0LE1LD_1RA1LF_1RG0LF_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD1LE_0RE1RD_1LA1RF_1LG0RF_1LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_14 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RA_1RE1LE_0LC0LF_1RC0LC_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LA_1LE1RE_0RC0RF_1LC0RC_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_15 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RC_1LE1LD_0RF0LC_0RA1RF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LC_1RE1RD_0LF0RC_0LA1LF_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_213_16 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RE_1LB1LD_0LF1RE_1RA0LG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LE_1RB1RD_0RF1LE_1LA0RG_1LC0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_17 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RG_0LE1LD_1RE1RF_1RG0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LG_0RE1RD_1LE1LF_1LG0LC_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_18 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1LE_1RE1LD_1RF0LC_1LE1RA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD1RE_1LE1RD_1LF0RC_1RE1LA_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_19 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1RB_1LF1LE_0LG0LD_1LE1LF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD1LB_1RF1RE_0RG0RD_1RE1RF_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_213_20 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_1RE0LE_1LD0LF_0LG0RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LA_1LE0RE_1RD0RF_0RG0LA_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_213_21 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_1RE0LE_1LD0LF_0LG0RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LA_1LE0RE_1RD0RF_0RG0LA_1RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_213_22 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RE_1RE0LE_1LD0LF_0LG1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LE_1LE0RE_1RD0RF_0RG1LF_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_213_23 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RG_1RE0LE_1LD0LF_0LG1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LG_1LE0RE_1RD0RF_0RG1LF_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_213_24 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RG_1RE0LE_1LD0LF_1LC0RA_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LG_1LE0RE_1RD0RF_1RC0LA_1LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
