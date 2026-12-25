(* CTL7D_247.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 247) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_00 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD0RA_1LD1RA_1LA0LF_1LB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD0LA_1RD1LA_1RA0RF_1RB1RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_01 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RE_0LA1LD_1RA0LF_0LG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LE_0RA1RD_1LA0RF_0RG1RE_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_02 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RE_0LA1LD_1RA0LF_1LG1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LE_0RA1RD_1LA0RF_1RG1RE_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_03 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_1LA0LD_0LG1LB_1RB1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LF_1RA0RD_0RG1RB_1LB1LA_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_04 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RE_1LD0LA_1RF1LE_0RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD0LE_1RD0RA_1LF1RE_0LG0LD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_05 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1LG_1LB0RF_1LG1LF_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD1RG_1RB0LF_1RG1RF_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_06 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RG_1RF1LE_1RA0LC_---1RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD0LG_1LF1RE_1LA0RC_---1LA_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_07 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD---_1LE0RA_1LF1LE_0RG0LA_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD---_1RE0LA_1RF1RE_0LG0RA_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_08 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD---_1LE0RA_1LF1LE_0RG0LA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD---_1RE0LA_1RF1RE_0LG0RA_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_09 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD---_1LE0RA_1LG0RB_0RD0LA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD---_1RE0LA_1RG0LB_0LD0RA_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_10 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD---_1LE0RA_1RG0RB_0RD0LA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD---_1RE0LA_1LG0LB_0LD0RA_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_11 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD0RF_1LE---_0LD0LA_1RG1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD0LF_1RE---_0RD0RA_1LG1RF_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_12 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1LE0RA_0LB1LF_1LG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1RE0LA_0RB1RF_1RG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_13 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1LE0RA_1LF1LE_0RD0LA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1RE0LA_1RF1RE_0LD0RA_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_14 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1LE0RA_1RE1LF_1LG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1RE0LA_1LE1RF_1RG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_15 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1LE0RA_1RF1LF_1LG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1RE0LA_1LF1RF_1RG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_16 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD1LC_1LE0RC_---0LF_1LB1LA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD1RC_1RE0LC_---0RF_1RB1RA_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_17 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD1RE_0LC0RA_1LF---_1LG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD1LE_0RC0LA_1RF---_1RG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_18 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD---_1RE0RG_1LF1RE_0LB0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD---_1LE0LG_1RF1LE_0RB0RE_1LD0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_19 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD0RE_1LE0RA_0LF1LG_0RB1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD0LE_1RE0LA_0RF1RG_0LB1RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_20 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD0RE_1LE1LF_0LF1LG_0RB1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD0LE_1RE1RF_0RF1RG_0LB1RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_21 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD1RD_1LA0RE_1LD0RF_0RG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_0RD1LD_1RA0LE_1RD0LF_0LG1LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_22 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RE_1LA1RE_0RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LE_1RA1LE_0LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_23 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RB_0LA0LE_0LE1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LB_0RA0RE_0RE1RF_0RA0RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_247_24 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RB_0LA0LE_0LE1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LB_0RA0RE_0RE1RF_0RA1RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
