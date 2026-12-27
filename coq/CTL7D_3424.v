(* CTL7D_3424.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3424) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_00 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0RA_1LE1RA_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0LA_1RE1LA_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_01 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RG_1LE0RB_0RF0LB_1RD1RC_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LG_1RE0LB_0LF0RB_1LD1LC_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_1RB0LE_0RG1LF_0LG1LA_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_1LB0RE_0LG1RF_0RG1RA_0LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_0LB1LE_1RC0RB_1RA0RG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_0RB1RE_1LC0LB_1LA0LG_0RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_04 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_0LE0RF_1LB1RE_0RB1RA_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LG_0RE0LF_1RB1LE_0LB1LA_0LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_05 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_0LE1LC_1LB1RF_1RE1RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LG_0RE1RC_1RB1LF_1LE1LB_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_06 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RG_1RF1LB_0LF0LB_1RA1RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LG_1LF1RB_0RF0RB_1LA1LG_1RD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_07 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RG_1RF1LB_1LD0LB_1RA1LG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LG_1LF1RB_1RD0RB_1LA1RG_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LC_1LE1RG_1LF0LF_1RC0LE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1RC_1RE1LG_1RF0RF_1LC0RE_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_09 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0LC_0RD0LE_1RF1LB_1RG0LB_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0RC_0LD0RE_1LF1RB_1LG0RB_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_10 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RA_0LD0LE_1LB1RE_1RG0RF_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LA_0RD0RE_1RB1LE_1LG0LF_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_11 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LE_1RE1RG_1LC0LF_0LE0RC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RE_1LE1LG_1RC0RF_0RE0LC_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_12 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1LE1RG_0LB1RF_1LB0RD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_1RE1LG_0RB1LF_1RB0LD_0LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3424_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RC_1LE1RE_1LG1LF_1LE0RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LC_1RE1LE_1RG1RF_1RE0LB_1RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0RF0LE_1RB0LD_1LA0LE_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0LF0RE_1LB0RD_1RA0RE_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_15 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LB_1LE0RC_0RB0LF_0LE1LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0RB_1RE0LC_0LB0RF_0RE1RE_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3424_16 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1RG1LE_0LF0RD_1RB1RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1LG1RE_0RF0LD_1LB1LD_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_17 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LE_1RE1RD_1LF0RA_1RE0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0RE_1LE1LD_1RF0LA_1LE0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_18 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0RG_0LE1LD_1RF0LE_1RB0RB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0LG_0RE1RD_1LF0RE_1LB0LB_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_19 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RA_1LA0LD_1LF0RC_0LG0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LA_1RA0RD_1RF0LC_0RG0RG_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_20 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RF_1LE0LE_1RB0LD_0RG0RC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LF_1RE0RE_1LB0RD_0LG0LC_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_21 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_0LB0RA_1RF0LG_1LE1RC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LB_0RB0LA_1LF0RG_1RE1LC_1RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_22 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LG_0LE1LD_1RA1LG_0RD0RE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RG_0RE1RD_1LA1RG_0LD0LE_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_23 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_1RF1LC_0RB0LE_1RA0RG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_1LF1RC_0LB0RE_1LA0LG_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3424_24 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RB_0LE0RG_0RF1LE_0LG0LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LB_0RE0LG_0LF1RE_0RG0RF_1LA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
