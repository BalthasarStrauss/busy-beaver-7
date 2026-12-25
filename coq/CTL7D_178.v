(* CTL7D_178.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 178) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_00 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0RD_1RC1RB_1LA0LF_0LB0RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1RE0LD_1LC1LB_1RA0RF_0RB0LG_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_01 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0LD_0RE1LE_1LA0RF_0RG1LB_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LD0RD_0LE1RE_1RA0LF_0LG1RB_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_02 : ~halts (TM_from_str "1RB---_0LC1LF_1RE0LD_1LC1LB_1RG0RF_1RC0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LE0RD_1RC1RB_1LG0LF_1LC0LD_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_03 : ~halts (TM_from_str "1RB---_0LC1LG_0RD1LB_1RE0LA_1RF0RD_1RA1RD_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_0LD1RB_1LE0RA_1LF0LD_1LA1LD_0RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_178_04 : ~halts (TM_from_str "1RB---_0LC1RC_0RD0RC_1LE0RB_0LF1LA_1LG1LD_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_0LD0LC_1RE0LB_0RF1RA_1RG1RD_0LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_05 : ~halts (TM_from_str "1RB---_0LC1RC_0RG1LD_1LA0LE_1LC1LF_0LC1LE_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_0LG1RD_1RA0RE_1RC1RF_0RC1RE_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_06 : ~halts (TM_from_str "1RB---_0LC1RC_1LD0LD_1LE0LF_0RB1RF_1RG0LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1RD0RD_1RE0RF_0LB1LF_1LG0RD_0LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_07 : ~halts (TM_from_str "1RB---_0LC1RC_1LE0RD_1RC1LA_1RF0LB_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1RE0LD_1LC1RA_1LF0RB_1LA1LG_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_08 : ~halts (TM_from_str "1RB---_0LC1RC_1RE0RD_1LB0RG_1LF1RA_1RG0LF_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1LE0LD_1RB0LG_1RF1LA_1LG0RF_0RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_09 : ~halts (TM_from_str "1RB---_0LC1RC_1RE1LD_1LE1RD_1LF0RG_0RD0LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1LE1RD_1RE1LD_1RF0LG_0LD0RF_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_178_10 : ~halts (TM_from_str "1RB---_0LC1RD_0LG1LD_1RE0RB_0RG1LF_---1LC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0RG1RD_1LE0LB_0LG1RF_---1RC_0LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_11 : ~halts (TM_from_str "1RB---_0LC1RD_1LD1LC_0RE0LG_0RC1RF_0RG0LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RD1RC_0LE0RG_0LC1LF_0LG0RB_1LA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_12 : ~halts (TM_from_str "1RB---_0LC1RD_1LD1LC_0RE0LG_0RC1RF_0RG0RE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RD1RC_0LE0RG_0LC1LF_0LG0LE_1LA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_13 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LC1LG_0LF1RF_0RG1RA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LE0RD_1RC1RG_0RF1LF_0LG1LA_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_14 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_0RA0RG_1RF0LE_1RD0RE_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RC_0LA0LG_1LF0RE_1LD0LE_0RB1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_15 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_0RA0RG_1RF0LE_1RD0RE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RC_0LA0LG_1LF0RE_1LD0LE_0RB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_16 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_0RA0RG_1RF0LE_1RD0RF_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RC_0LA0LG_1LF0RE_1LD0LF_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_17 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_0RA1RG_1RF0LE_1RD0LC_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RC_0LA1LG_1LF0RE_1LD0RC_0RF0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_18 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1LC_0RB0LG_1RF0RD_1RA1RF_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RD1RC_0LB0RG_1LF0LD_1LA1LF_0RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_19 : ~halts (TM_from_str "1RB---_0LC1RE_1RG1LD_0RB0LB_1RF1RB_1LG0RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1LG1RD_0LB0RB_1LF1LB_1RG0LA_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_178_20 : ~halts (TM_from_str "1RB---_0LC1RF_0LE1LD_0RE1LG_0RA1LF_1RD0RB_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0RE1RD_0LE1RG_0LA1RF_1LD0LB_0LF1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_21 : ~halts (TM_from_str "1RB---_0LC1RG_0LD1LC_0RE0LG_0LF1RF_1LD1RD_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_0RD1RC_0LE0RG_0RF1LF_1RD1LD_1RF0LA") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_22 : ~halts (TM_from_str "1RB---_0LC1RG_1LA0LD_1LE1LB_0RF0LD_1LG1RE_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RA0RD_1RE1RB_0LF0RD_1RG1LE_1LD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_23 : ~halts (TM_from_str "1RB---_0LC1RG_1RD1LC_0LB1LE_0LF1LE_0RA0LG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LD1RC_0RB1RE_0RF1RE_0LA0RG_1LF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_178_24 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_0LE1LG_1LF0LD_0LA1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_0RE1RG_1RF0RD_0RA1LE_0LB0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
