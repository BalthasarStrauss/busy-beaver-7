(* CTL7D_5498.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5498) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_00 : ~halts (TM_from_str "1RB---_0LC0LD_1RF0LD_0LE0RC_1LC1RB_0RG0RB_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LF0RD_0RE0LC_1RC1LB_0LG0LB_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1LD_0RA1LB_0RG1LC_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1RD_0LA1RB_0LG1RC_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_02 : ~halts (TM_from_str "1RB---_0LC0RG_0LE1LD_1LB0LB_0RF0RA_1RC1RA_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0RE1RD_1RB0RB_0LF0LA_1LC1LA_0LF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_03 : ~halts (TM_from_str "1RB---_0LC1RE_0LG1LD_1LA1LF_1RB0LC_0RE1LE_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RG1RD_1RA1RF_1LB0RC_0LE1RE_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_04 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0RD_0RE0LF_1LB1RA_1RB1LG_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RD0LD_0LE0RF_1RB1LA_1LB1RG_0RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RC_1LB1LE_1RF0LF_0LA0RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LC_1RB1RE_1LF0RF_0RA0LG_1RD0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_06 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RE_0LE1LD_1LF1LB_1LD1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LE_0RE1RD_1RF1RB_1RD1RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LF_0LD1RA_1LE1RC_0RB0RG_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RF_0RD1LA_1RE1LC_0LB0LG_0LF1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_0LD0RA_1LE0LA_0RB0RG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_0RD0LA_1RE0RA_0LB0LG_1RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RE_1LC1LA_1LF0RD_1LG0RB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LE_1RC1RA_1RF0LD_1RG0LB_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_10 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RB_1LE0LA_0LE1RF_0RD0RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LB_1RE0RA_0RE1LF_0LD0LG_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_11 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1LE_1LC---_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD1RE_1RC---_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_12 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RD_1LE0RG_0LA0LF_0LB0LD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LD_1RE0LG_0RA0RF_0RB0RD_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5498_13 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0RG_1LE1RB_0LF0LE_0RB0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0LG_1RE1LB_0RF0RE_0LB0RC_0RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_14 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RG_0LD0LE_0LF1RA_1RF0RB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LG_0RD0RE_0RF1LA_1LF0LB_0LC0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_15 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RC_0LE1LA_1LF1LC_0RB0LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LC_0RE1RA_1RF1RC_0LB0RG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_16 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RD_0LE0RD_1RB1LF_1LG1LC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LD_0RE0LD_1LB1RF_1RG1RC_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5498_17 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RA_0LE1RB_1LF1LD_1RE0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LA_0RE1LB_1RF1RD_1LE0RG_1LC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_18 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LE_1RC0RA_0RF1LC_1LE1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD0RE_1LC0LA_0LF1RC_1RE1LG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_19 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0LD_1LE0RD_1RF0LG_1RB0RF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RA0RD_1RE0LD_1LF0RG_1LB0LF_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_20 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_0RC0RF_0RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_0LC0LF_0LG---_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_21 : ~halts (TM_from_str "1RB---_1LC0RB_0RD0LC_1RE1LD_1RA1RF_1RD1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LD0RC_1LE1RD_1LA1LF_1LD1RG_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_22 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_1RE0RF_0RE0LA_1RB0LE_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RG0RD_1LE0LF_0LE0RA_1LB0RE_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_23 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1RD_0RE0RB_1LE0RF_1LB0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1LD_0LE0LB_1RE0LF_1RB0LG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5498_24 : ~halts (TM_from_str "1RB---_1LC1RD_0RE0LD_1RE0LF_1RB0RA_1RC0LG_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LE0RD_1LE0RF_1LB0LA_1LC0RG_0LG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
