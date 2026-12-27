(* CTL7D_3379.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3379) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RF1LD_1LE0RG_0LB1LA_1RC1LC_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LF1RD_1RE0LG_0RB1RA_1LC1RC_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1LC_1LE1LB_1RF1LA_0LB1RF_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1RC_1RE1RB_1LF1RA_0RB1LF_1LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3379_03 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1LD_1LB0LB_0RF1RG_0RA1RE_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RE1RD_1RB0RB_0LF1LG_0LA1LE_0LC1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_04 : ~halts (TM_from_str "1RB---_0LC1LG_1LD1LC_0RE0LC_1RF1RE_0RA1RB_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1RD1RC_0LE0RC_1LF1LE_0LA1LB_0LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_05 : ~halts (TM_from_str "1RB---_0LC1RD_1LG0RD_0RE0RA_0RF0LG_1LB1LA_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RG0LD_0LE0LA_0LF0RG_1RB1RA_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3379_06 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LB_1RE1RF_1LF0LE_1RG0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0LD0RB_1LE1LF_1RF0RE_1LG0RG_1RD0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RE_1LB0LF_0RC0RF_1RG0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LE_1RB0RF_0LC0LF_1LG0RD_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RF_1LD0LF_1LG0RC_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LF_1RD0RF_1RG0LC_0RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_09 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_0LG0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_0RG0LB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_10 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RG_1LD0LE_0LA1RA_0LC0RB_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LG_1RD0RE_0RA1LA_0RC0LB_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_0LE1RA_1LG1RF_1RE0RE_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_0RE1LA_1RG1LF_1LE0LE_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_12 : ~halts (TM_from_str "1RB---_0RC0RC_0RD1RA_1LE1LE_1LF0LD_1RG0LE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD1LA_1RE1RE_1RF0RD_1LG0RE_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LD_1LE0LD_1RF0LC_0RB0RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RD_1RE0RD_1LF0RC_0LB0LG_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_14 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LD_0LE0LC_1LA0LD_1RG1RA_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RD_0RE0RC_1RA0RD_1LG1LA_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_15 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0RF_1LF0LC_0LA1RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0LF_1RF0RC_0RA1LG_1RE0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_16 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RD_0LE0RG_1RD0LF_1LE0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LD_0RE0LG_1LD0RF_1RE0RE_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3379_17 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC0LE_0RG0RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RE_1RE1LA_1RC0RE_0LG0LA_0RE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_18 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LC_0RE1LF_1LA0LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1RC_0LE1RF_1RA0RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_19 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LD_0RE1LG_1LA1RD_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RD_0LE1RG_1RA1LD_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_20 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RF_0LE1LE_0LF0LD_1RG0RC_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LF_0RE1RE_0RF0RD_1LG0LC_0RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_21 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_0RE1RB_1LE1RF_1RG0LC_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_0LE1LB_1RE1LF_1LG0RC_1LD1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_22 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0LG_1LA1RF_1LF0RB_1LD0LC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0RG_1RA1LF_1RF0LB_1RD0RC_1RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_23 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RE_1LE1LF_0LA0LF_1RA1LD_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LE_1RE1RF_0RA0RF_1LA1RD_1RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3379_24 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
