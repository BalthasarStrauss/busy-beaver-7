(* CTL7D_314.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 314) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LF0LD_1LA0RC_0RA1RA_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RF0RD_1RA0LC_0LA1LA_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LG1LD_1LA---_0RF0LF_1RB0RF_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RG1RD_1RA---_0LF0RF_1LB0LF_1LE1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1LD_1RE0RB_1RC0LE_1RD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA1RD_1LE0LB_1LC0RE_1LD0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_03 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LG1LD_1RE0LA_1LA0RF_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RG1RD_1LE0RA_1RA0LF_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_04 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RC1LD_1LE1RB_0LF0LG_0RG---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LC1RD_1RE1LB_0RF0RG_0LG---_0LD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_05 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_0LA0RE_1LC1LE_0LA0RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_0RA0LE_1RC1RE_0RA0LG_0LB1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_06 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RG_1RA0LE_1LF1LE_0LA0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LG_1LA0RE_1RF1RE_0RA0RE_1LD0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_07 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RD_1RE0RF_0LF1RA_0LG1LF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0LD_1LE0LF_0RF1LA_0RG1RF_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_08 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RF_1LE0RE_1RA0LA_0LB0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0LF_1RE0LE_1LA0RA_0RB0RG_1RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_09 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1RG_---0LE_0LA1LF_1RF0RB_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1LG_---0RE_0RA1RF_1LF0LB_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_10 : ~halts (TM_from_str "1RB0LC_1RC0LG_1RD0RB_0LE1RE_1RA1RF_1LG---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1LD0LB_0RE1LE_1LA1LF_1RG---_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_11 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RF_1LB1LE_0LD0LA_1LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LF_1RB1RE_0RD0RA_1RD1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_314_12 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RG_1LA1LE_0LD1LF_0RC---_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LG_1RA1RE_0RD1RF_0LC---_0RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_13 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LA_1LE0LA_1LF1RA_1RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_0LD1RA_1RE0RA_1RF1LA_1LB0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_14 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1LF_1RB0RA_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE1RF_1LB0LA_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_15 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1LD_1LA1LD_0RG1RF_1LD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1RD_1RA1RD_0LG1LF_1RD0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RC_1LA1LD_1RG1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1LC_1RA1RD_1LG1LF_1RC0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_17 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD0RE_0LE0RG_1LF0RA_1LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0LD0LE_0RE0LG_1RF0LA_1RA1RF_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_18 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_0RF1LA_1LE0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_0LF1RA_1RE0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_19 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_1RF1LA_1RC1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_1LF1RA_1LC1LC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_314_20 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1LA_1LE0RG_0LC0LA_0RD---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD1RA_1RE0LG_0RC0RA_0LD---_1LA1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_21 : ~halts (TM_from_str "1RB0LC_1RC1LB_0RD1LE_1LA1RD_1LG0LF_1RC0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_0LD1RE_1RA1LD_1RG0RF_1LC0LA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_22 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB0RE_1RA0LB_0LA1RF_0RG1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RB0LE_1LA0RB_0RA1LF_0LG1LC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_23 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RB_0LA1LC_1LG0RF_0RB1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1LB_0RA1RC_1RG0LF_0LB1LE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_24 : ~halts (TM_from_str "1RB0LC_1RC1RD_0LB0RF_0LE---_0LA1LE_0RG0RE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0RB0LF_0RE---_0RA1RE_0LG0LE_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
