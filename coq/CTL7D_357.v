(* CTL7D_357.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 357) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_00 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_1LB0LG_1RF1LE_1RG0LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_1RB0RG_1LF1RE_1LG0RD_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_01 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1LG0RB_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1RG0LB_0LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_02 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RG_1LD0LE_0LA1RA_0LC0RB_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LG_1RD0RE_0RA1LA_0RC0LB_1RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LC0LD_1RE0LG_0RF0RG_1LD0RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RC0RD_1LE0RG_0LF0LG_1RD0LB_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LA_1LE0RA_0RC0LD_0LG1LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RA_1RE0LA_0LC0RD_0RG1RF_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_357_05 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RB_1LE1RA_1RF0LE_0LG1RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LB_1RE1LA_1LF0RE_0RG1LA_0RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_06 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_1LF1RA_0RF0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_1RF1LA_0LF0RA_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_07 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LA_0RE0RB_1RF0LF_1LB0RD_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RA_0LE0LB_1LF0RF_1RB0LD_1RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RG_1LE0LB_1LF1LD_1RD0LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LG_1RE0RB_1RF1RD_1LD0RE_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RD_1LE1RC_0LF0LD_1RF0LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LD_1RE1LC_0RF0RD_1LF0RG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_10 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LG_0LE0RB_0LA0LF_1RA0LD_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RG_0RE0LB_0RA0RF_1LA0RD_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_357_11 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LA_1LE0RB_1RF0LD_0RA0RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RA_1RE0LB_1LF0RD_0LA0LG_0RG0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_12 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0RC_1LE0LF_1LD1LF_0LG1LE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1LD0LC_1RE0RF_1RD1RF_0RG1RE_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LD_1LE0LC_1RF0LC_0RB0RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RD_1RE0RC_1LF0RC_0LB0LG_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_14 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LF_1LE0RA_0RC0LD_1LG1RD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RF_1RE0LA_0LC0RD_1RG1LD_1LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_15 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RE_1RC1LE_1RF0LG_1RD1RG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LE_1LC1RE_1LF0RG_1LD1LG_0RD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_16 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RA_0LE0LG_1LF0RC_1RB0LD_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LA_0RE0RG_1RF0LC_1LB0RD_1RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_357_17 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC0LE_0RG0RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RE_1RC1LA_1RC0RE_0LG0LA_0RE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_18 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1LE0RG_1LF0LD_1RB0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RG_1RE0LG_1RF0RD_1LB0RE_0RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_19 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RA_1RE1LF_1LD0RF_1RG0LC_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LA_1LE1RF_1RD0LF_1LG0RC_1LD1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_20 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RD_1LE0RB_1LG0LF_0LG1RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD1LD_1RE0LB_1RG0RF_0RG1LD_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_21 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RD_1LE0RB_1LG1RF_1RG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD1LD_1RE0LB_1RG1LF_1LG1RF_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_22 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB0LG_1LB0RF_0RA0RG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB0RG_1RB0LF_0LA0LG_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_23 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RG0LF_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LG0RF_0LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_357_24 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LG_1LB0RF_0LB0LE_1RC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RG_1RB0LF_0RB0RE_1LC0LD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
