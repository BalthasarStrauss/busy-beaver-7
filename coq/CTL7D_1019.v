(* CTL7D_1019.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1019) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RG_1RD1LE_0LF0LB_1RF0RC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LG_1LD1RE_0RF0RB_1LF0LC_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_01 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LB1RF_1LB0LF_1RG1LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RB1LF_1RB0RF_1LG1RE_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RG0LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LG0RD_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1019_03 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RA_1RE0LF_1RF0RF_1LD0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LA_1LE0RF_1LF0LF_1RD0RG_1LB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_04 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RG_1LF0LF_0LB0LE_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LG_1RE0LG_1RF0RF_0RB0RE_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_05 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LE_1LD0RE_0RF1LE_1RA0LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RE_1RD0LE_0LF1RE_1LA0RF_0LB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_06 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RD_0RE1LD_1RA1RF_1LF0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LD_0LE1RD_1LA1LF_1RF0RG_0RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_07 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0LE1RD_0LF0RC_1RF1LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0RE1LD_0RF0LC_1LF1RB_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_08 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RG_1LE0LC_0LF0LE_1RF1LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD1LG_1RE0RC_0RF0RE_1LF1RD_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_09 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RE_1LE0LD_0RB0LF_1LC1LG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LE_1RE0RD_0LB0RF_1RC1RG_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_10 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1RE0LF_1LD1LF_1RD0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1LE0RF_1RD1RF_1LD0RG_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_11 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RA_1LE0RG_0LF0LD_1LB0LE_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0LA_1RE0LG_0RF0RD_1RB0RE_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RD_0RF0LE_1LF0LD_1LD1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LD_0LF0RE_1RF0RD_1RD1LG_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_13 : ~halts (TM_from_str "1RB---_1RC0RC_1LC0RD_1RA1LE_0RF0LD_1LG1RF_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RC0LD_1LA1RE_0LF0RD_1RG1LF_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_14 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RA_0LE0LD_1LF0LB_1RG0LC_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LA_0RE0RD_1RF0RB_1LG0RC_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_15 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RG_0RC1RE_1LF0LE_1LD1LB_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD1LG_0LC1LE_1RF0RE_1RD1RB_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_16 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RA_0LF1RB_0RF1RE_1RG0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LA_0RF1LB_0LF1LE_1LG0RG_1RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_17 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_1LE0LE_1RB0LD_0RG1LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_1RE0RE_1LB0RD_0LG1RE_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_18 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RD_0LE1LD_0RA0LE_1RG1RF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LD_0RE1RD_0LA0RE_1LG1LF_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_19 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LE0LE_1RF0LD_1RC0RE_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RE0RE_1LF0RD_1LC0LE_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_20 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0RF_1LE1RF_1LB0LE_1RG1LB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD0LF_1RE1LF_1RB0RE_1LG1RB_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_21 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RG1RA_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LG1LA_0RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_22 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LF_1LE0RG_1RF1LC_0RD0LE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD0RF_1RE0LG_1LF1RC_0LD0RE_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_23 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0RF_1LA1LB_1LG0RB_1LE1LA_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD0LF_1RA1RB_1RG0LB_1RE1RA_0RD0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1019_24 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RA_1LF0LE_0LC0LD_0RG1LG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LA_1RF0RE_0RC0RD_0LG1RG_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
