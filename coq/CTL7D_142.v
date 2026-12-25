(* CTL7D_142.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 142) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_00 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0RF0LA_1LC0LB_---0RB_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LA_0LF0RA_1RC0RB_---0LB_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD---_1LD1LA_0RD0LF_1LE0LG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD---_1RD1RA_0LD0RF_1RE0RG_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LA_1LA---_1RF0LE_1LA1LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0RA_1RA---_1LF0RE_1RA1RF_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1LA0LD_---1LF_0LD0LA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LB_1RA0RD_---1RF_0RD0RA_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1LA0LD_---1LF_0LD0LA_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LB_1RA0RD_---1RF_0RD0RA_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_05 : ~halts (TM_from_str "1RB1LF_0LC0LE_1RC0RD_1LB1RD_---0LF_0LG0RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RE_1LC0LD_1RB1LD_---0RF_0RG0LG_0RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_06 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RD1LB_0RE---_0RA1RE_1RG1LA_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1LD1RB_0LE---_0LA1LE_1LG1RA_0RF0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LF1LD_0RB---_1LB0RA_1RG0LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RF1RD_0LB---_1RB0LA_1LG0RF_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_142_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1RD1LC_---1RE_1LF0RC_1LC0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1LD1RC_---1LE_1RF0LC_1RC0RG_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_142_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1RD1LC_---1RE_1LF0RC_1RC0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1LD1RC_---1LE_1RF0LC_1LC0RG_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_10 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LD1LC_0RE1RA_---1RD_1LG0LA_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RD1RC_0LE1LA_---1LD_1RG0RA_0LG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_11 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LD1LC_0RE1RA_---1RD_1LG0LA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RD1RC_0LE1LA_---1LD_1RG0RA_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_12 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LD1LC_0RE1RA_---1RD_1LG0LA_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RD1RC_0LE1LA_---1LD_1RG0RA_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_13 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LD1LC_0RE1RF_---1RD_1RB1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RD1RC_0LE1LF_---1LD_1LB1RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_14 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LE1LD_0RB1RA_1LG0LA_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_---1RD_1RE1RD_0LB1LA_1RG0RA_0LG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_15 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LE1LD_0RB1RA_1LG0LA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_---1RD_1RE1RD_0LB1LA_1RG0RA_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_16 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_1LE1LD_0RB1RF_1RB1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_---1RD_1RE1RD_0LB1LF_1LB1RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_17 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1LG_1RE0LA_0RF1RD_1LC0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1RG_1LE0RA_0LF1LD_1RC0LG_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_18 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0LE_1LE0RG_1LG1RA_0LA0LF_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0RE_1RE0LG_1RG1LA_0RA0RF_0RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_19 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RF_1RE0RG_1LA1LA_0RB0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1LF_1LE0LG_1RA1RA_0LB0RE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_20 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD1RA_1LE0LE_---0LF_1LB0LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_0RD1LA_1RE0RE_---0RF_1RB0RG_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_21 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1RD_1LB0RG_1LF---_0LG0RB_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1LD_1RB0LG_1RF---_0RG0LB_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_22 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_1LE---_0LA1LE_1LE0LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_1RE---_0RA1RE_1RE0RG_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_23 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_1LE---_0LA1LE_1RE0LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_1RE---_0RA1RE_1LE0RG_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_142_24 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1LE0RA_1LA0LE_1RE1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LG_1RE0LA_1RA0RE_1LE1RC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
