(* CTL7D_6059.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6059) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1RG_1LE1RA_0RA0LF_0LG0LE_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1LD1LG_1RE1LA_0LA0RF_0RG0RE_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6059_01 : ~halts (TM_from_str "1RB---_0LC0LE_1RA1LD_1LA0RF_0RF0LB_1RG1RF_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LA1RD_1RA0LF_0LF0RB_1LG1LF_1RE1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_02 : ~halts (TM_from_str "1RB---_0LC0LF_0RD1LB_1RE1RG_0RF1LE_0LA1LC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_0LD1RB_1LE1LG_0LF1RE_0RA1RC_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_03 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1LD_0RA---_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1RD_0LA---_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_1LG0RA_0RG0LD_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_1RG0LA_0LG0RD_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LG1RD_1RE1RA_1LF1RC_1LB0LG_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RG1LD_1LE1LA_1RF1LC_1RB0RG_0LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_06 : ~halts (TM_from_str "1RB---_0LC0RG_0RF1LD_0LE0LD_0RF1LC_1LA0RA_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LF1RD_0RE0RD_0LF1RC_1RA0LA_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_07 : ~halts (TM_from_str "1RB---_0LC1RD_1RF0LD_0LE0RC_1LC0LD_0RG0RB_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LF0RD_0RE0LC_1RC0RD_0LG0LB_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_08 : ~halts (TM_from_str "1RB---_0LC1RD_1RF0LD_0LE0RC_1LC0LD_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LF0RD_0RE0LC_1RC0RD_0LG1LF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_09 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RB_0LD0LE_0LF1RA_1RF0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LB_0RD0RE_0RF1LA_1LF0LG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_10 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LE_0RE1RD_1LF0LE_1LC0LB_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1RE_0LE1LD_1RF0RE_1RC0RB_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_11 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RC_1LE0RA_0RA1LF_1RE1LB_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LC_1RE0LA_0LA1RF_1LE1RB_0RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_12 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1LG_0RE0LA_1LF0RA_0LF1RD_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1RG_0LE0RA_1RF0LA_0RF1LD_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_0LD1RA_1LE0RC_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_0RD1LA_1RE0LC_1LG0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_14 : ~halts (TM_from_str "1RB---_0RC0RF_1LD---_0LD1RE_1RB0RG_1LF0RE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD---_0RD1LE_1LB0LG_1RF0LE_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_15 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LE_0RC0RG_0LE1RA_1LF0RD_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RE_0LC0LG_0RE1LA_1RF0LD_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_16 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE0RB_0LE0RA_1LF1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE0LB_0RE0LA_1RF1RA_1RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_17 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE1LC_0LE1RA_1LF0RB_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE1RC_0RE1LA_1RF0LB_0LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_18 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LE1RG_0LE0RA_1LF1LA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RE1LG_0RE0LA_1RF1RA_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_19 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LE_0LE1LE_1RA1LF_1LG0LC_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RE_0RE1RE_1LA1RF_1RG0RC_1RB0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_20 : ~halts (TM_from_str "1RB---_0RC1LB_0LD1RF_1RC1LE_0LA1LD_1RG0LB_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_0RD1LF_1LC1RE_0RA1RD_1LG0RB_0LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_21 : ~halts (TM_from_str "1RB---_0RC1LC_0RD1LF_0RE1RD_1LA0LC_1LC0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0LD1RF_0LE1LD_1RA0RC_1RC0RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_22 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_0RB1LE_0LF1RG_0LG0RB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_0LB1RE_0RF1LG_0RG0LB_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_23 : ~halts (TM_from_str "1RB---_0RC1LE_0LD0RG_1RC1LB_1LF0LC_1LD0LA_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0RD0LG_1LC1RB_1RF0RC_1RD0RA_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6059_24 : ~halts (TM_from_str "1RB---_0RC1LF_1LB0RD_0RE1RD_1LC1LE_1LD0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RB0LD_0LE1LD_1RC1RE_1RD0RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
