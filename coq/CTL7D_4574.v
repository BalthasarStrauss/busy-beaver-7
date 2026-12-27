(* CTL7D_4574.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4574) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_00 : ~halts (TM_from_str "1RB---_0LC1RD_0LD1LD_1RE0LG_1RG0RF_1RD1RA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0RD1RD_1LE0RG_1LG0LF_1LD1LA_1LB1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_01 : ~halts (TM_from_str "1RB---_0LC1RD_1LA0LC_1LE0RG_0RD0LF_0LF1LC_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RA0RC_1RE0LG_0LD0RF_0RF1RC_1RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_02 : ~halts (TM_from_str "1RB---_0LC1RG_1RE0RD_1RC1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LE0LD_1LC1LF_0RF0LA_1RD1RG_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_03 : ~halts (TM_from_str "1RB---_0RC---_0RD0RG_1LE1LF_0LE1RD_0LA0LF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_0LD0LG_1RE1RF_0RE1LD_0RA0RF_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RG_0LD0LE_1LF0LF_0LA1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LG_0RD0RE_1RF0RF_0RA1RA_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_05 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RD_1LB0RE_1LF1LG_0LF1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LD_1RB0LE_1RF1RG_0RF1LE_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_06 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LF_0LE0RE_0RA1LF_1LD0LB_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0RF_0RE0LE_0LA1RF_1RD0RB_1LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_07 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LG_1LE0LG_1LC0LF_0LE0LD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RG_1RE0RG_1RC0RF_0RE0RD_1LC1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_08 : ~halts (TM_from_str "1RB---_1LC0LD_1LF1LA_1LA1RE_0RE0RB_0RG0LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RF1RA_1RA1LE_0LE0LB_0LG0RF_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_09 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_1LA1RF_0RF1LG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_1RA1LF_0LF1RG_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_1LB1RF_1LE1LD_1RG0RF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_1RB1LF_1RE1RD_1LG0LF_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_11 : ~halts (TM_from_str "1RB---_1LC0LF_1LA1RD_0RD0RE_1LF0LC_1LG1RE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RA1LD_0LD0LE_1RF0RC_1RG1LE_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_12 : ~halts (TM_from_str "1RB---_1LC0LF_1LB0LD_1RE0LD_0RE1RC_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RB0RD_1LE0RD_0LE1LC_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RA1LG_0RB1LF_1LE1LB_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_1LA1RG_0LB1RF_1RE1RB_0RE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_14 : ~halts (TM_from_str "1RB---_1LC0RD_0RC1LA_0RD0RE_1LF0LB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LC1RA_0LD0LE_1RF0RB_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_15 : ~halts (TM_from_str "1RB---_1LC0RD_0RG1RB_1LE1LG_0LE1LF_1LA0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LG1LB_1RE1RG_0RE1RF_1RA0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_16 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LA_1LG0RE_1LF0LC_0LF1RD_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1RA_1RG0LE_1RF0RC_0RF1LD_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_17 : ~halts (TM_from_str "1RB---_1LC1LE_0LC1LD_1LA0LD_1RF0LE_0RG0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RC1RD_1RA0RD_1LF0RE_0LG0RE_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_18 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1RB_1LE0RB_---0LF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1LB_1RE0LB_---0RF_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_19 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1RE0LF_1RB0RG_0RG0LG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RA0RD_1LE0RF_1LB0LG_0LG0RG_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4574_20 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_1RE0LE_1RF0LF_0LC1RD_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_1LE0RE_1LF0RF_0RC1LD_1LA1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_21 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LE_0LE0RB_0LF0RE_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0RE_0RE0LB_0RF0LE_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_22 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RE_1LG0RE_1LF1LB_0LF0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0RD1LE_1RG0LE_1RF1RB_0RF0LC_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_23 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RD0RD_0LF1LE_0LC1LA_---1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LD0LD_0RF1RE_0RC1RA_---1LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4574_24 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LF0LD_1RD0RE_1LC0RG_---1LA_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RF0RD_1LD0LE_1RC0LG_---1RA_0LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
