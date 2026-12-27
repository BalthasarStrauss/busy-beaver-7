(* CTL7D_2841.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2841) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD1LC_1RE0LE_0RF1LG_0LG1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD1RC_1LE0RE_0LF1RG_0RG1LE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_01 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RG_0LE1LE_1RF0LD_0RE1RC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LG_0RE1RE_1LF0RD_0LE1LC_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_02 : ~halts (TM_from_str "1RB---_0LC0LG_0LE1LD_1LC0RG_0LF0RD_1RG0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_0RE1RD_1RC0LG_0RF0LD_1LG0RC_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2841_03 : ~halts (TM_from_str "1RB---_0LC0RD_0RE1LD_1LC1RE_1RA1LF_0LB0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0LE1RD_1RC1LE_1LA1RF_0RB0LG_0RA1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_04 : ~halts (TM_from_str "1RB---_0LC0RF_0LE1LD_0LE1LG_1RA0LC_0RG1RF_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RE1RD_0RE1RG_1LA0RC_0LG1LF_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_05 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE1LC_0RG1RF_1RC0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE1RC_0LG1LF_1LC0LG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_06 : ~halts (TM_from_str "1RB---_0LC1LC_1RD0LB_1RE0RD_1RF0RA_0RG1RE_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD0RB_1LE0LD_1LF0LA_0LG1LE_1RB0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_07 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LF_1RE1RG_1LC0RF_1LE0RG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0LD0RF_1LE1LG_1RC0LF_1RE0LG_1RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_1RE0RA_1LF1RB_0LC0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_1LE0LA_1RF1LB_0RC0RG_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0LD_1RF0LC_1RE0LE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LG_0RE0RD_1LF0RC_1LE0RE_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_10 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0RE_1LE1RA_0LG1LF_0LE1RB_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_0RD0LE_1RE1LA_0RG1RF_0RE1LB_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2841_11 : ~halts (TM_from_str "1RB---_0RC0RD_1LB1RD_1RE0LF_1LF0RA_1LC0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RB1LD_1LE0RF_1RF0LA_1RC0RG_1RB0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_12 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LE_0LC0LE_1RF0LG_1RA0RF_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RE_0RC0RE_1LF0RG_1LA0LF_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LC1RD_1LE0LE_1RB0LF_1RG0LD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RC1LD_1RE0RE_1LB0RF_1LG0RD_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_14 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RA_1LE0LF_0LF0LD_1RB1LG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LA_1RE0RF_0RF0RD_1LB1RG_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_15 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LD_0RE1LG_1LA1RD_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RD_0LE1RG_1RA1LD_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_16 : ~halts (TM_from_str "1RB---_0RC1RA_0RD0LG_1LD1RE_1RF1LE_0RB1RG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0LD0RG_1RD1LE_1LF1RE_0LB1LG_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_17 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LD_1RE1RA_0LF1LB_0LG1LF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RD_1LE1LA_0RF1RB_0RG1RF_0LA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_18 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LG_1RE0LF_1LD0RB_0LC1LF_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RG_1LE0RF_1RD0LB_0RC1RF_0RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_19 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RA_1LB1LG_0RF1LF_0RB0LG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LA_1RB1RG_0LF1RF_0LB0RG_0RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_20 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LE_1LD1LE_1RF1LE_0RA0LC_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RE_1RD1RE_1LF1RE_0LA0RC_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_21 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1RD_1LE0RA_1LF0LF_1RG0LE_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LF1LD_1RE0LA_1RF0RF_1LG0RE_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_22 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LC_1RD1LE_1RF0LE_0RG0RD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RC_1LD1RE_1LF0RE_0LG0LD_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_23 : ~halts (TM_from_str "1RB---_1LC0LC_1RE0LD_1RC0LC_0RB0RF_0LA1RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LE0RD_1LC0RC_0LB0LF_0RA1LG_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2841_24 : ~halts (TM_from_str "1RB---_1LC0LG_1RE1LD_0LB1LB_0RF1RE_1RA0RB_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE1RD_0RB1RB_0LF1LE_1LA0LB_1LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
