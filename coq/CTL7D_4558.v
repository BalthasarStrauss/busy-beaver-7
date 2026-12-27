(* CTL7D_4558.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4558) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_00 : ~halts (TM_from_str "1RB---_0LC0LE_1LB1RD_1LC0RD_1RF1RB_1RG0RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RB1LD_1RC0LD_1LF1LB_1LG0LA_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_01 : ~halts (TM_from_str "1RB---_0LC0RD_1LA0LB_1RE0LF_1LD0RG_0LF1LB_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RA0RB_1LE0RF_1RD0LG_0RF1RB_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LA0LD_1LB0LD_0RE0RF_1LG0LB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RA0RD_1RB0RD_0LE0LF_1RG0RB_0RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_03 : ~halts (TM_from_str "1RB---_0LC0RF_1RE0RD_1RC1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LE0LD_1LC1LF_0RF0LA_1RD1RG_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_04 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RG_1LD0LE_1LF0LA_1RF1LE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD0LG_1RD0RE_1RF0RA_1LF1RE_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_05 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RG_1LD0LE_1LF0LB_0LA1LE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD0LG_1RD0RE_1RF0RB_0RA1RE_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RG_1LD0LE_1LF0RC_0LA1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD1LG_1RD0RE_1RF0LC_0RA1RE_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_07 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RG_1LD0LE_1LF---_0LA1LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0LG_1RD0RE_1RF---_0RA1RE_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_08 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RG_1LD0LE_1LF0LA_1RF1LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0LG_1RD0RE_1RF0RA_1LF1RE_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_09 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_0LE0LA_0LG1LA_1LF1LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RF_0RE0RA_0RG1RA_1RF1RE_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1LD0LE_1LF1LA_0LA1LE_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1RD0RE_1RF1RA_0RA1RE_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1LD1RE_0LA1LF_1LE0LF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1RD1LE_0RA1RF_1RE0RF_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_12 : ~halts (TM_from_str "1RB---_0RC0RC_0RD1RG_1LE1LF_0LE1RD_0LA0LF_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD1LG_1RE1RF_0RE1LD_0RA0RF_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_13 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LD_1LE0RB_1LF0LC_1LD0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RD_1RE0LB_1RF0RC_1RD0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_14 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0RF_1LE1LG_0LE1RF_1LB0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD0LF_1RE1RG_0RE1LF_1RB0RB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_15 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LC_0RD0RE_1LF1LA_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD0RC_0LD0LE_1RF1RA_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_16 : ~halts (TM_from_str "1RB---_1LC0LC_1RF1LD_1LE0LD_0RF1RG_0LE0RB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LF1RD_1RE0RD_0LF1LG_0RE0LB_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_17 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1LA_1LA1RE_0RE0RB_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RF1RA_1RA1LE_0LE0LB_0RF1RG_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_18 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_0LE0RF_1LF0LD_1RG0LC_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_0RE0LF_1RF0RD_1LG0RC_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4558_19 : ~halts (TM_from_str "1RB---_1LC0LE_0LF1RD_1RF0LB_0RF0LA_1LD0RG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RF1LD_1LF0RB_0LF0RA_1RD0LG_0LB1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_20 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA1LF_1LD1LB_0LG1LD_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_1LA1RF_1RD1RB_0RG1RD_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_21 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_0RD1RE_1LF0LC_1LA1LG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_0LD1LE_1RF0RC_1RA1RG_0LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_22 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1LA0LB_1RF0RF_1LG0LD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1RA0RB_1LF0LF_1RG0RD_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_23 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RE1LG_0RA0RF_1RF1RB_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LE1RG_0LA0LF_1LF1LB_1RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4558_24 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1RC_0LE0RB_1LF0RE_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1LC_0RE0LB_1RF0LE_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
