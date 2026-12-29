(* CTL7D_6334.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6334) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_00 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE0RF_1LC0LA_0RB1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LF_1RE0LF_1RC0RA_0LB1LG_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_01 : ~halts (TM_from_str "1RB---_0RC0RC_0LD0RF_1LE0RF_1LC1LA_0RG1RF_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0RD0LF_1RE0LF_1RC1RA_0LG1LF_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_02 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0RF_1LE0RF_1LC1LA_0RG1RF_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_0RD0LF_1RE0LF_1RC1RA_0LG1LF_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_03 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LE0RB_0LE1RA_1LB---_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RE0LB_0RE1LA_1RB---_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_04 : ~halts (TM_from_str "1RB---_0RC1LB_0RD1LF_1LE0RF_0LB1RF_0LG1RA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_0LD1RF_1RE0LF_0RB1LF_0RG1LA_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_05 : ~halts (TM_from_str "1RB---_0RC1RF_1LC0LD_1LE0LC_1RB0RG_0LG1RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RC0RD_1RE0RC_1LB0LG_0RG1LE_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_06 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RC_1LE1LB_0LF0RA_1LG1LB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LD0LC_1RE1RB_0RF0LA_1RG1RB_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_07 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0RC_1LB0LF_1LF1RB_1LG1RA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD0LC_1RB0RF_1RF1LB_1RG1LA_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LF1LD_1LE1RE_0RB0RE_0LC1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RF1RD_1RE1LE_0LB0LE_0RC1LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_09 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_0LE1RA_1LF0RA_0LC0LE_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_0RE1LA_1RF0LA_0RC0RE_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LD_0LE1RA_1LF0RA_0LC0LE_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RD_0RE1LA_1RF0LA_0RC0RE_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_11 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_1RB0LE_1LB1LF_1LA0RF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LC_1LB0RE_1RB1RF_1RA0LF_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_12 : ~halts (TM_from_str "1RB---_1RC0RA_0LC1LD_1RA0LE_1LF0RA_1RD0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RC1RD_1LA0RE_1RF0LA_1LD0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_13 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_0LE1LD_0LF0RB_1LB0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LG_0RE1RD_0RF0LB_1RB0LD_1LA0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RB1LE_0LD1LF_1LG0RC_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1LB1RE_0RD1RF_1RG0LC_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_15 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1RA_0RE0LE_1RA0LF_1RG0LD_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1LA_0LE0RE_1LA0RF_1LG0RD_0LG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6334_16 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RD0LD_1LA1RC_0RF---_1RB1RG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LD0RD_1RA1LC_0LF---_1LB1LG_0LB1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_17 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LG_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_18 : ~halts (TM_from_str "1RB0LB_1RC1RA_0RD0RC_0RE0LG_1LF---_0LF1LB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LA_0LD0LC_0LE0RG_1RF---_0RF1RB_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_19 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RC_1LE1LG_0RB0LF_1LA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LC_1RE1RG_0LB0RF_1RA---_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_20 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LG_0LE1RA_1RF---_0RB0LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD1RG_0RE1LA_1LF---_0LB0RA_1RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_21 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RF_0LB1LE_1LF1RB_0RG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LF_0RB1RE_1RF1LB_0LG1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_22 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1LE0LF_1LC1LD_0LG1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1RE0RF_1RC1RD_0RG1RF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_23 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1LD_0RA1LB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE1RD_0LA1RB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6334_24 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1LD_0LC1LG_0RB---_1RG1LA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LE1RD_0RC1RG_0LB---_1LG1RA_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
