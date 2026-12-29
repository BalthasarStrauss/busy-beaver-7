(* CTL7D_6186.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6186) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_00 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE0RF_0RG0LA_0RB1RF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LF_1RE0LF_0LG0RA_0LB1LF_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_01 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_1LE0RF_0LE1RD_1LA---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_1RE0LF_0RE1LD_1RA---_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_02 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LA_1LE1RB_0RB0LF_0LE0LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RA_1RE1LB_0LB0RF_0RE0RG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_03 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RB_0LD1LE_0LB0RC_0LG0LA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LB_0RD1RE_0RB0LC_0RG0RA_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_04 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RC_1LD1LE_0LF1LF_0LG0LA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0LC_1RD1RE_0RF1RF_0RG0RA_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_05 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LF_1RE0RD_1RA1LF_1LB0RG_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RF_1LE0LD_1LA1RF_1RB0LG_0RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_06 : ~halts (TM_from_str "1RB---_1LC1LD_0LF1LA_1LF1RE_0RB0RE_1LB0RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RF1RA_1RF1LE_0LB0LE_1RB0LG_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LB1LD_0LE1LA_0RA1RC_1LG0RF_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RB1RD_0RE1RA_0LA1LC_1RG0LF_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LB1LD_0LE1LA_0RA1RF_1LG0RF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RB1RD_0RE1RA_0LA1LF_1RG0LF_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_09 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RF_1LB0LE_0RB0LD_0LA0RG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LF_1RB0RE_0LB0RD_0RA0LG_0RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_10 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_1LE0RD_1LG1RB_1LA0LD_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LE_1RE0LD_1RG1LB_1RA0RD_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_11 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1RE0LE_0LB0RE_1LG1LF_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LC_1LE0RE_0RB0LE_1RG1RF_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_12 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LF_0RE0RA_0LF0RA_1LG0LE_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1RF_0LE0LA_0RF0LA_1RG0RE_0RC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6186_13 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RD1RC_1LE0LG_1LF---_1LA1LG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LC_0LD1LC_1RE0RG_1RF---_1RA1RG_0LC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RC0LF_1LA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LC0RF_1RA1RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_15 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD0RA_1LB0LF_0LC1LD_1LA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD0LA_1RB0RF_0RC1RD_1RA1RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_16 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RE1RG_0RD1LF_0LD1LB_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_0LE1LG_0LD1RF_0RD1RB_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_17 : ~halts (TM_from_str "1RB0LC_1LC1LG_0RF0LD_0RD1LE_1LB0LC_1RB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_0LF0RD_0LD1RE_1RB0RC_1LB1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_18 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD---_1LD0LE_0LE1RA_0RA0RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1RD---_1RD0RE_0RE1LA_0LA0LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_19 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LA0RD_1LE1RG_1LF1LD_0RG0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RA0LD_1RE1LG_1RF1RD_0LG0RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_20 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1RC_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6186_21 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA0LF_---0RE_1LF1LB_0RG0LC_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_0RA0RF_---0LE_1RF1RB_0LG0RC_1LE1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_22 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_1LB1LE_1LF0RC_1RB---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LE_1RB1RE_1RF0LC_1LB---_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1LG_0LE1LE_1RC0LF_1LA1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1RG_0RE1RE_1LC0RF_1RA1RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6186_24 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RB_0LE0LC_0RA0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LB_0RE0RC_0LA0RF_0RD1RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
