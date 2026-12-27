(* CTL7D_5660.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5660) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_00 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_0RE1LG_1RC1RF_1RE0LD_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LA1RD_0LE1RG_1LC1LF_1LE0RD_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_01 : ~halts (TM_from_str "1RB---_1LC0RE_0RG1LD_1LE0LC_1RF0LE_1RA1RB_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LG1RD_1RE0RC_1LF0RE_1LA1LB_1RC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0LG0RB_0LF0RA_1RC1LD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RE0LD_0RG0LB_0RF0LA_1LC1RD_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_03 : ~halts (TM_from_str "1RB---_1LC1RC_0LD1RB_1LF1RE_1LD0RE_0LE1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RD1LB_1RF1LE_1RD0LE_0RE1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_04 : ~halts (TM_from_str "1RB---_1LC1RE_0RG0LD_1RA0LF_0RD1RA_0LC0LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LG0RD_1LA0RF_0LD1LA_0RC0RB_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_0RE1LE_0LF0RG_0RG0LA_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_0LE1RE_0RF0LG_0LG0RA_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_1RG0LE_0RG1LF_1LD0LB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LB_1LG0RE_0LG1RF_1RD0RB_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_07 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_0RE1LB_1LF1RA_0LG0LF_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_0LE1RB_1RF1LA_0RG0RF_0LD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5660_08 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RG_1LF0RE_1LF0RC_1RE0LB_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LG_1RF0LE_1RF0LC_1LE0RB_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_09 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RA_0RE0LF_1RF1RB_1LB1LG_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD1LA_0LE0RF_1LF1LB_1RB1RG_0RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_10 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0RF_1LE0LF_1LD0RB_0LG1RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD0LF_1RE0RF_1RD0LB_0RG1LA_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5660_11 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1LE_1LE1RD_1RF0LE_0RG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD1RE_1RE1LD_1LF0RE_0LG1LA_0RD0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_12 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_0RC1LE_1LF0LB_0LG0LB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_0LC1RE_1RF0RB_0RG0RB_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_13 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1LA_1LE0RC_0LF0LE_0RG0LB_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD1RA_1RE0LC_0RF0RE_0LG0RB_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_14 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RB_1LE0LF_0RB0LD_1LG0RB_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD1LB_1RE0RF_0LB0RD_1RG0LB_0LE0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_15 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_1LA1LE_1RD1LF_1LG0RB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_1RA1RE_1LD1RF_1RG0LB_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5660_16 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1RG_1RE0LF_1LD0RA_0RB0LG_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1LG_1LE0RF_1RD0LA_0LB0RG_0RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5660_17 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD---_1LE1LA_1RG1LF_0LD0RB_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD---_1RE1RA_1LG1RF_0RD0LB_1LF1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5660_18 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LC1RF_0RB1LF_1RD0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LE_1RC1LF_0LB1RF_1LD0RA_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_19 : ~halts (TM_from_str "1RB0LA_1LB1LC_1LD0RG_0RE0LC_---1RF_0RA1RE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1RC_1RD0LG_0LE0RC_---1LF_0LA1LE_1RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_20 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1LD_1LA0LE_0RF1RB_1RG0LC_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1RD_1RA0RE_0LF1LB_1LG0RC_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_21 : ~halts (TM_from_str "1RB0LB_0LC1RF_---1LD_0LE1LD_1LA0RF_1RE0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_---1RD_0RE1RD_1RA0LF_1LE0RG_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_22 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD1RG_1LA1RE_1RC0RA_0LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1LD1LG_1RA1LE_1LC0LA_0RA1RB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_23 : ~halts (TM_from_str "1RB0LB_0RC0RF_0RD---_1LE1RD_0RB1LF_1LC0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_0LD---_1RE1LD_0LB1RF_1RC0RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5660_24 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RC_0LE1LA_1RB0RB_0LG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LC_0RE1RA_1LB0LB_0RG1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
