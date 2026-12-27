(* CTL7D_6025.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6025) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_00 : ~halts (TM_from_str "1RB---_0LB1RC_1LB0RD_0RE0RC_1LE0RF_1LC0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RB0LD_0LE0LC_1RE0LF_1RC0LG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_01 : ~halts (TM_from_str "1RB---_0LC0LE_1LE0RD_1LE0LB_1RF0LG_0RA1RC_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RE0LD_1RE0RB_1LF0RG_0LA1LC_0LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LG1LD_0LE0RF_1RF1RA_0RG0LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RG1RD_0RE0LF_1LF1LA_0LG0RD_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_03 : ~halts (TM_from_str "1RB---_0LC0RC_1LA0RD_1LE1RD_1LB1LF_1RB1LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RA0LD_1RE1LD_1RB1RF_1LB1RG_0LG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_04 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LB_0LE1RD_1LC0RA_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LD1RB_0RE1LD_1RC0LA_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_05 : ~halts (TM_from_str "1RB---_0LC1RD_1RF0LD_0LE0RC_1LC1RB_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LF0RD_0RE0LC_1RC1LB_0LG1LF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_06 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1RC1RG_1RB1LF_0LE0LB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_1LC1LG_1LB1RF_0RE0RB_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RC_0LE1LB_0RF0RB_0LA1LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LC_0RE1RB_0LF0LB_0RA1RG_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1LE0RC_1LB1LE_0LE0LA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1RE0LC_1RB1RE_0RE0RA_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6025_09 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0RG_1LE1RA_0LE1LF_0RF1RD_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD0LG_1RE1LA_0RE1RF_0LF1LD_1RG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_10 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1LA_0RB0LE_1LE0LF_1LG0RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RC1RA_0LB0RE_1RE0RF_1RG0LA_1LF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_11 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_1RE1LE_1LF1RC_1RC1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD0RB_1LE1RE_1RF1LC_1LC1RG_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RD_0LE1RG_0LG0LF_1LE0RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LD_0RE1LG_0RG0RF_1RE0LA_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_13 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0RF_1LE0LD_1RG1LF_1RE1RD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0LF_1RE0RD_1LG1RF_1LE1LD_1LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_14 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LG_1RA0RE_0RD0RF_1LB0RD_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RG_1LA0LE_0LD0LF_1RB0LD_0RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_15 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_0RF0RE_0RF1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_0LF0LE_0LF1LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_16 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_1LA0RF_0RF1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_1RA0LF_0LF1LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_17 : ~halts (TM_from_str "1RB---_1LC0LF_0RD1LB_0RE0LC_0RA1RE_1RA0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD1RB_0LE0RC_0LA1LE_1LA0RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_18 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LC1LE_0LF1LF_0RG1RB_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1RA_0RC1RE_0RF1RF_0LG1LB_1LG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_19 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1RD_0RE0RB_1LG0RF_1LB0RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1LD_0LE0LB_1RG0LF_1RB0LG_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_20 : ~halts (TM_from_str "1RB---_1LC0RD_1LB1RD_1LG0RE_0RF0RB_1LC0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RB1LD_1RG0LE_0LF0LB_1RC0LC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_21 : ~halts (TM_from_str "1RB---_1LC0RD_1RC1LD_0LE0LG_0RF0LC_0RG1RB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LC1RD_0RE0RG_0LF0RC_0LG1LB_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_22 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_0LE0LD_1RC1LB_---0RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RF1RD_0RE0RD_1LC1RB_---0LA_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_23 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RA0RE_0RF1LE_1RG0LE_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RB_1LA0LE_0LF1RE_1LG0RE_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6025_24 : ~halts (TM_from_str "1RB---_1LC1LG_0LB1RD_0RF0RE_1LB0RD_1LE0RB_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RB1LD_0LF0LE_1RB0LD_1RE0LB_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
