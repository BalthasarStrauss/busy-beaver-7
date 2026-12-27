(* CTL7D_3209.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3209) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_00 : ~halts (TM_from_str "1RB---_1LC0LB_0RD0LB_1RE1RC_0LF1RG_1RF1LE_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LD0RB_1LE1LC_0RF1LG_1LF1RE_0LC0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_01 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1RF1RE_1RG0LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1LF1LE_1LG0RD_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_02 : ~halts (TM_from_str "1RB---_1LC0LD_0LD0LB_0LE0LC_0LF0RD_1RF0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RD0RB_0RE0RC_0RF0LD_1LF0LG_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_03 : ~halts (TM_from_str "1RB---_1LC0LD_0LD0LB_1RE0LB_0RF0LD_1RG0RD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RD0RB_1LE0RB_0LF0RD_1LG0LD_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RF0LD_1LE0LA_1LC0LB_1RG0RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LF0RD_1RE0RA_1RC0RB_1LG0LG_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_05 : ~halts (TM_from_str "1RB---_1LC0LG_1LE1LD_1RE0LC_1RF0RD_1LB1RE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RE1RD_1LE0RC_1LF0LD_1RB1LE_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3209_06 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1RB_0RF1LE_0LF1LA_1RB0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RD1LB_0LF1RE_0RF1RA_1LB0RG_0RD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3209_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LD_1RE0LF_1RB1RG_0RA0LE_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LD0RD_1LE0RF_1LB1LG_0LA0RE_0RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LD_1RA1RE_1RF0RB_0RC0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RD_1LA1LE_1LF0LB_0LC0RG_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_09 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LC_1RE0LE_0RB0LF_1LG1LA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RC_1LE0RE_0LB0RF_1RG1RA_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_10 : ~halts (TM_from_str "1RB---_1LC0RD_0RA1LD_0LC1RE_1RC0LF_0LC0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LA1RD_0RC1LE_1LC0RF_0RC0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RG1RD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LG1LD_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RD_1LC1RE_0RB1RB_1LG0LC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF0LD_1RC1LE_0LB1LB_1RG0RC_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_1RE1LF_0RB1RE_0LB0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RC_1LE1RF_0LB1LE_0RB0RG_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_14 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE1RG_1RF0LC_0RA0LF_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE1LG_1LF0RC_0LA0RF_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_1LE1RG_1RA0LE_1RD1RF_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_1RE1LG_1LA0RE_1LD1LF_1LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_0LE1RA_1RG1RD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_0RE1LA_1LG1LD_0RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_17 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_0LE0RB_1RF0LC_0RA---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_0RE0LB_1LF0RC_0LA---_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_18 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LC0RE_0LF0RB_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RC0LE_0RF0LB_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_19 : ~halts (TM_from_str "1RB---_1LC0RG_1RG1LD_1LE0LB_1RF0LF_0LD1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LG1RD_1RE0RB_1LF0RF_0RD1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_20 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LB_1RE0RA_0RF0RG_1RA1RE_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RB_1LE0LA_0LF0LG_1LA1LE_0LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_21 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_0LE1RG_1LF0LD_1RB0RB_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE0RD_0RE1LG_1RF0RD_1LB0LB_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_22 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1RG0RE_1RC1RA_0LC1LG_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1LG0LE_1LC1LA_0RC1RG_0RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_23 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0LD_1LB0LF_1LA0RF_0RE1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE0RD_1RB0RF_1RA0LF_0LE1RC_0RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3209_24 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_0LE1LG_1RF1RA_1RE0RB_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_0RE1RG_1LF1LA_1LE0LB_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
