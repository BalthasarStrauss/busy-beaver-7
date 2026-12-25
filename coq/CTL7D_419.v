(* CTL7D_419.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 419) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_00 : ~halts (TM_from_str "1RB---_1LC0LA_1LE0RD_1RG0LE_1LF0LB_0LD1LC_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1RE0LD_1LG0RE_1RF0RB_0RD1RC_0LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_01 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LC_1RD1LE_1RG1RF_1RA0RE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RC_1LD1RE_1LG1LF_1LA0LE_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RD1RC_1LE1RG_0LF1LE_0RC0LF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LD1LC_1RE1LG_0RF1RE_0LC0RF_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_03 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LB_1LE1LC_1RE0RF_0RG0RA_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RB_1RE1RC_1LE0LF_0LG0LA_0RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_04 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB0RF_0RG1LC_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB0LF_0LG1RC_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_05 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1RC_1LE1RA_1RG0LF_1RE0LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1LC_1RE1LA_1LG0RF_1LE0RE_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_06 : ~halts (TM_from_str "1RB---_1LC0LC_1RG1LD_0LE1LB_1LF1LA_0RB0RC_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LG1RD_0RE1RB_1RF1RA_0LB0LC_0LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_07 : ~halts (TM_from_str "1RB---_1LC0LE_1RF1LD_1RE0RC_0RA1LB_0RD1RG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LF1RD_1LE0LC_0LA1RB_0LD1LG_1RB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_08 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0LG_0RA1RB_0LD1RC_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0RG_0LA1LB_0RD1LC_1LF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_09 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB0LF_1LD0RF_0RE1LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB0RF_1RD0LF_0LE1RC_1RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_10 : ~halts (TM_from_str "1RB---_1LC0RB_0RD0LD_1LE1LE_1RF0LC_1RG1RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LD0RD_1RE1RE_1LF0RC_1LG1LE_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_11 : ~halts (TM_from_str "1RB---_1LC0RB_1LD0LB_1RE0LC_1RG0RF_1RD0RC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD0RB_1LE0RC_1LG0LF_1LD0LC_0LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_12 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0RD_0LG0RC_1RF1RA_1RD0LF_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LE0LD_0RG0LC_1LF1LA_1LD0RF_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_13 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1LB_1RE0LC_0RD1RF_1RA1RG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RD1RB_1LE0RC_0LD1LF_1LA1LG_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_14 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC1RG_1RF0RG_0RG1RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RE0RD_1RC1LG_1LF0LG_0LG1LA_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_15 : ~halts (TM_from_str "1RB---_1LC0RC_1LA1RD_1RE1RD_1RF0RA_1LG1LF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RA1LD_1LE1LD_1LF0LA_1RG1RF_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_16 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LD_1RE0LE_0RB0LF_1LG1LA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RD_1LE0RE_0LB0RF_1RG1RA_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_17 : ~halts (TM_from_str "1RB---_1LC0RD_0LG0LD_1LE0LC_0RF1RG_1LF1RE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RG0RD_1RE0RC_0LF1LG_1RF1LE_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_18 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0LB_0RF0LE_1LD0LF_0RG1LA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA0RB_0LF0RE_1RD0RF_0LG1RA_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_419_19 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0RB_1RE1LG_1LF1RF_1RB1LC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA0LB_1LE1RG_1RF1LF_1LB1RC_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_20 : ~halts (TM_from_str "1RB---_1LC0RE_0LG1LD_0RB1LB_0LD0RF_1RA0LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RG1RD_0LB1RB_0RD0LF_1LA0RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_21 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0LC_1LF1RC_0LG---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0RC_1RF1LC_0RG---_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_22 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0RF_1LF1RC_0LG0LA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0LF_1RF1LC_0RG0RA_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_23 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LB_1RG1RE_1LC0LF_0LC0RC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD1RB_1LG1LE_1RC0RF_0RC0LC_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_419_24 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1LE_0LA0LC_1RG0RB_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA1RE_0RA0RC_1LG0LB_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
