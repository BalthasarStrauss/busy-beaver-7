(* CTL7D_183.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 183) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_00 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RF_0LE1RD_1LA0LF_0LG0LD_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LF_0RE1LD_1RA0RF_0RG0RD_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_01 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RF_0LE1RD_1LA0LF_0LG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LF_0RE1LD_1RA0RF_0RG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_183_02 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LA_1LE1RG_1LF0LD_1RE0LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RA_1RE1LG_1RF0RD_1LE0RE_0LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_03 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LC_1LE1RA_0LF0LE_0RG1LC_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RC_1RE1LA_0RF0RE_0LG1RC_1LG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_04 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LC_1LE1RA_0LF0LE_0RG1LC_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RC_1RE1LA_0RF0RE_0LG1RC_1LG1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_05 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RA_1LE0RD_0LG1LF_0RG0LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0LA_1RE0LD_0RG1RF_0LG0RE_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_06 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RG_1LE0LE_0LF1LD_1RB0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0RD1LG_1RE0RE_0RF1RD_1LB0RA_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_07 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LE_1LE1LA_1LF0LD_1RG0LE_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RE_1RE1RA_1RF0RD_1LG0RE_0RB0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LC1RD_0LG0LE_0LF1RE_1LA0LD_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RC1LD_0RG0RE_0RF1LE_1RA0RD_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LC_0LE0RE_0RA1RF_1LC0RG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RC_0RE0LE_0LA1LF_1RC0LG_1LD1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_10 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LE_0LE1LD_1LF0LC_1RG0RE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RE_0RE1RD_1RF0RC_1LG0LE_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LF_0LE0RG_1RD0LF_1LE0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RF_0RE0LG_1LD0RF_1RE0RE_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RD_0LE0LF_0RG0LF_1LE0LE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LD_0RE0RF_0LG0RF_1RE0RE_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LG_0RE0LC_1LF1RD_1RC0RA_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RG_0LE0RC_1RF1LD_1LC0LA_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_14 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RA_1LE0LG_1RB0RF_1RC0LD_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LA_1RE0RG_1LB0LF_1LC0RD_1RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_15 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RD_1LE0LD_1LA0LC_1RB1RG_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LD_1RE0RD_1RA0RC_1LB1LG_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_16 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RE_1LE0LC_1LB0LB_1RC1LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LE_1RE0RC_1RB0RB_1LC1RG_1RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_17 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LE0RA_0LF1RE_1LA0LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RE0LA_0RF1LE_1RA0RG_0RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_18 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LA_1LE1RA_1RD0LF_0RG0LE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RA_1RE1LA_1LD0RF_0LG0RE_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_183_19 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RG1RA_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LG1LA_0RF0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_183_20 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RG1RA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LG1LA_1LB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_21 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LF0LE_0RG0LF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RE_1RC1LA_1RF0RE_0LG0RF_0RD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_22 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1RB_1LC1LB_0LG0RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RE_1LE1LB_1RC1RB_0RG0LG_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_23 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LF_0LE1RG_0LB1LE_0LD0LA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RF_0RE1LG_0RB1RE_0RD0RA_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_183_24 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_0LE1RG_0LB1LE_0LD0LA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RG_0RE1LG_0RB1RE_0RD0RA_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
