(* CTL7D_184.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 184) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_00 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RG_1RE0LD_1LF0LG_1RA1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LG_1LE0RD_1RF0RG_1LA1RG_1RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_01 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1LF_1LE1RA_1RD0LF_0RG0LE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD1RF_1RE1LA_1LD0RF_0LG0RE_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_02 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RC_0LE0RE_0RA1RF_1LG0RC_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD1LC_0RE0LE_0LA1LF_1RG0LC_1RD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_03 : ~halts (TM_from_str "1RB---_0RC0RG_1LC0RD_0LE0LD_1RA0LF_1LD0LG_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RC0LD_0RE0RD_1LA0RF_1RD0RG_0LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LC0RD_1LF1LE_0LF0LA_1RB0LD_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RC0LD_1RF1RE_0RF0RA_1LB0RD_1LF0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_05 : ~halts (TM_from_str "1RB---_0RC0RG_1LC0RD_1LF1LE_0LF0LA_1RB0LD_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RC0LD_1RF1RE_0RF0RA_1LB0RD_1LF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LC0RD_1LF1LE_0LF1LA_1RB0LD_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RC0LD_1RF1RE_0RF1RA_1LB0RD_1LF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LC1RD_0LF0LE_0LG0LD_0LE0RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RC1LD_0RF0RE_0RG0RD_0RE0LA_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LC_0LE1RD_0RA0LF_1RC1LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RC_0RE1LD_0LA0RF_1LC1RF_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LF_1RE1LD_0RA1LC_0LD0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RF_1LE1RD_0LA1RC_0RD0RC_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RA_0LE0LD_1LB0LF_1RC0LD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LA_0RE0RD_1RB0RF_1LC0RD_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RA_1LE0LC_0RF0LD_0RC1RC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LA_1RE0RC_0LF0RD_0LC1LC_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RB_1LE1LA_1LF0LE_1RB0LD_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LB_1RE1RA_1RF0RE_1LB0RD_0LF0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE0LD_1RA0LF_1LD0RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE0RD_1LA0RF_1RD0LA_0RE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_184_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE1RA_1RD0LF_1LE0RC_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LB_0RE1LA_1LD0RF_1RE0LC_0RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_15 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE0RA_0LG0LF_0LD0LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_0RE0LA_0RG0RF_0RD0RE_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_16 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_1LE0LF_0RC0LD_1LD0RA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_1RE0RF_0LC0RD_1RD0LA_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_17 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LA_1RE1RA_1LF1LB_1LG0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RA_1LE1LA_1RF1RB_1RG0RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_18 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LC_0LE1LG_0LF1LE_1RA1RC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RC_0RE1RG_0RF1RE_1LA1LC_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_19 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LC_1LE1RA_0LF0LE_0RG1LC_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RC_1RE1LA_0RF0RE_0LG1RC_1LG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_20 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LC_1LE1RA_0LF0LE_0RG1LC_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RC_1RE1LA_0RF0RE_0LG1RC_1LG1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_21 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LA_1LE0LD_1RB0LF_1LD0LC_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1RA_1RE0RD_1LB0RF_1RD0RC_0LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_22 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RF_1LE0LF_0RC0LD_1LD0RA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LF_1RE0RF_0LC0RD_1RD0LA_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_23 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RG_1LE0LC_1LF0LB_0RB0LA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LG_1RE0RC_1RF0RB_0LB0RA_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_184_24 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_0RE0LF_1LE0RF_1RG1LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD0RB_0LE0RF_1RE0LF_1LG1RF_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
