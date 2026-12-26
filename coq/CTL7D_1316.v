(* CTL7D_1316.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1316) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RG_1LE0LE_0LF0LD_1RF0RC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1RD1LG_1RE0RE_0RF0RD_1LF0LC_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_01 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1RG_1RE1LF_1LD0RF_1RC0LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1LD1LG_1LE1RF_1RD0LF_1LC0RG_0RD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1316_02 : ~halts (TM_from_str "1RB---_0LB1LC_0RD1LD_0LF1RE_1RF0LE_1RG0RC_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0LD1RD_0RF1LE_1LF0RE_1LG0LC_0RB0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_03 : ~halts (TM_from_str "1RB---_0LC0LE_0RE1LD_1RB0LC_1RG1LF_0LE0LA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LE1RD_1LB0RC_1LG1RF_0RE0RA_0LD1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_04 : ~halts (TM_from_str "1RB---_0LC0LG_1RC1RD_0RE1LF_1LF1RA_0LB0LD_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1LC1LD_0LE1RF_1RF1LA_0RB0RD_0RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_05 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LC1LG_0RG0RF_1RB0RF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RC1RG_0LG0LF_1LB0LF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_06 : ~halts (TM_from_str "1RB---_0LC1RG_1RD0RD_1LE0LA_0LF1LE_1RG0LG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LD0LD_1RE0RA_0RF1RE_1LG0RG_0LB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_07 : ~halts (TM_from_str "1RB---_0RC---_1RD0LC_1LE0RF_0LF0LE_1LC1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_1LD0RC_1RE0LF_0RF0RE_1RC1LG_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_08 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RC_0LE0LA_1LF0LG_1LB0LF_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LC_0RE0RA_1RF0RG_1RB0RF_1RB1LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_09 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RA_1LE0LC_0LF0LE_1RG0LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LA_1RE0RC_0RF0RE_1LG0RG_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_10 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RB_1RE1LA_1LF1LC_1RG0LE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0RD1LB_1LE1RA_1RF1RC_1LG0RE_0LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_11 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LE_0LC0RA_1RF0RC_1LG0RE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RE_0RC0LA_1LF0LC_1RG0LE_1RB0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_12 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LD_1RE0LC_0RA1RG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RE0RD_1LE0RC_0LA1LG_1LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_13 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_0LE0LE_1LF0RA_1RD0LA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RG_0RE0RE_1RF0LA_1LD0RA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_14 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0LG_1RE0LC_1RF0RD_1LG0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1RD0RG_1LE0RC_1LF0LD_1RG0LA_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_15 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LG_1RE0RG_1LB1RF_1RA1LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RG_1LE0LG_1RB1LF_1LA1RG_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_16 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RB_0RE1RF_1LF0LA_0RB0LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LB_0LE1LF_1RF0RA_0LB0RG_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_17 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0RA_0RE1RG_0LF0LB_0LB1LE_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0LA_0LE1LG_0RF0RB_0RB1RE_1LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_18 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RA_1LE1RG_1RA1LF_1RB0LE_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LA_1RE1LG_1LA1RF_1LB0RE_1LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_19 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0LC_1LE0RG_0LF1RB_1LC0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0RC_1RE0LG_0RF1LB_1RC0RG_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1316_20 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LF_1RE1RA_1LF0LG_0LC0LE_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0RF_1LE1LA_1RF0RG_0RC0RE_0LC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_21 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LE_1LE1RA_0LF0LE_1LC0RD_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RE_1RE1LA_0RF0RE_1RC0LD_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_22 : ~halts (TM_from_str "1RB---_1LB1RC_0LF1RD_0LE0RD_1LF1LE_0RG0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0RF1LD_0RE0LD_1RF1RE_0LG0RD_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_23 : ~halts (TM_from_str "1RB---_1LC0LB_0LA0LD_1RE1LC_1RF0RG_1LB1RD_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RA0RD_1LE1RC_1LF0LG_1RB1LD_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1316_24 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_1LB1LF_1RG0RF_1LD1RE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_1RB1RF_1LG0LF_1RD1LE_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
