(* CTL7D_4191.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4191) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_00 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_1RF0LB_0LA1LB_1LD0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_1LF0RB_0RA1RB_1RD0LG_1LF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_01 : ~halts (TM_from_str "1RB---_1LC1LF_1RD1LB_1RF1RE_1RA0RF_0RG0LC_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LD1RB_1LF1LE_1LA0LF_0LG0RC_1RC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1LD_1RC0RE_1LF1LE_1RG0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1RD_1LC0LE_1RF1RE_1LG0RC_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_03 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LC_1RE0LD_1RB1RF_0LG1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RD0RC_1LE0RD_1LB1LF_0RG1LG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_04 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LB_1RC0LC_0RF0LD_0RG1RC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RB_1LC0RC_0LF0RD_0LG1LC_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_05 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1LA1LG_1RB0RF_1RE0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1RA1RG_1LB0LF_1LE0LG_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_06 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1LC0LG_1RE1RF_0RC0RA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LB0RD_1RC0RG_1LE1LF_0LC0LA_1LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_07 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_0RE1RD_0RG0LF_1LB1LF_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_0LE1LD_0LG0RF_1RB1RF_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0RE0LC_1RB1LB_0RE0RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0LE0RC_1LB1RB_0LE0LG_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0RE0LC_1RB1LB_0RE0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0LE0RC_1LB1RB_0LE0LG_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_10 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LB_1LE0LE_1RF0LD_0RG1RD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LD0RB_1RE0RE_1LF0RD_0LG1LD_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_11 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LB_0LE0RC_1LA0RF_1LE0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RB_0RE0LC_1RA0LF_1RE0RG_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_12 : ~halts (TM_from_str "1RB---_1RC0LB_0LC1RD_1LE0RF_0RA1LF_0RG0LE_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0RC1LD_1RE0LF_0LA1RF_0LG0RE_1LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_13 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RF_1RA0LE_1RB0LD_0RG1RD_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LF_1LA0RE_1LB0RD_0LG1LD_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_14 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RA_1LE0LD_1RF0LD_1RG0RE_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LA_1RE0RD_1LF0RD_1LG0LE_1LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_1LG0LE_0LA1LB_0RC1LB_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_1RG0RE_0RA1RB_0LC1RB_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_16 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1RE0RA_1LB0LF_0LG0RD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LB_1LE0LA_1RB0RF_0RG0LD_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_17 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RF_1LE1LE_1LB0LD_0LG1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LF_1RE1RE_1RB0RD_0RG1LG_0LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_18 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LF_0LB0RG_0LG1LC_1RD1LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1RF_0RB0LG_0RG1RC_1LD1RE_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_19 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_0LE1LD_1RF1LE_0RB0LD_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_0RE1RD_1LF1RE_0LB0RD_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_20 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_1LE0RA_0LF0LD_1RA0LD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_1RE0LA_0RF0RD_1LA0RD_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_21 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LC_1LE1RD_1LF0LG_1RG0RE_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RC_1RE1LD_1RF0RG_1LG0LE_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_22 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LD_0LE1RG_1LF1RB_1LG0LC_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RD_0RE1LG_1RF1LB_1RG0RC_0LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_23 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LF_1RE1RB_1RF1LF_1LC0LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RF_1LE1LB_1LF1RF_1RC0RG_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4191_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1RE0LD_0RC1LF_1RC0LF_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1LE0RD_0LC1RF_1LC0RF_1RD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
