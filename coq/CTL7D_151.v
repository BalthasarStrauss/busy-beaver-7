(* CTL7D_151.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 151) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_00 : ~halts (TM_from_str "1RB1RA_1RC0LB_0LD1RE_1LB1LD_1RF1LE_0RA1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_0RD1LE_1RB1RD_1LF1RE_0LA1LG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_01 : ~halts (TM_from_str "1RB1RA_1RC0LB_1RD0RA_1LE1LG_0LB0LF_1LD0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1LD0LA_1RE1RG_0RB0RF_1RD0LF_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_02 : ~halts (TM_from_str "1RB1RA_1RC0LB_1RD0RA_1LE1RE_0RC0LF_---1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1LD0LA_1RE1LE_0LC0RF_---1RG_0RE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_0LB1RE_0LA1LD_1LF0RF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_0RB1LE_0RA1RD_1RF0LF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_04 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_0LA1LD_1LF0RF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_0RA1RD_1RF0LF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_05 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1LF_1LB0RG_0LD1LE_---1LC_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD1RF_1RB0LG_0RD1RE_---1RC_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_06 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1LG_0LE0RA_0LF1LE_1LB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD1RG_0RE0LA_0RF1RE_1RB1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_07 : ~halts (TM_from_str "1RB1RA_1RC0LF_0LD1LF_0RE1LD_---0LF_1RG1LC_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_0RD1RF_0LE1RD_---0RF_1LG1RC_0RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_08 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RG_1LA0LE_---1LC_0LA1LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LG_1RA0RE_---1RC_0RA1RF_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_09 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LG_1RE0RA_1LB1RE_0LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD1RG_1LE0LA_1RB1LE_0RE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_10 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RE_0LF0LE_1LB0LD_1RF0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LE_0RF0RE_1RB0RD_1LF0LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_11 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD1LF_1LE0LD_0RB1LD_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD1RF_1RE0RD_0LB1RD_0LA1RG_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_12 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RG_1RF0LE_0LD0LC_0RE0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RD1LG_1LF0RE_0RD0RC_0LE0LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_151_13 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD0LE_1LB---_1LG0RF_1LA1RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1LD0RE_1RB---_1RG0LF_1RA1LA_0RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_14 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD1LG_0LE0RA_1LB1LF_0LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1LD1RG_0RE0LA_1RB1RF_0RE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_151_15 : ~halts (TM_from_str "1RB1RA_1RC0RF_0RD0LF_0RE---_1LA1RA_1LG0RE_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0LD0RF_0LE---_1RA1LA_1RG0LE_0RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_16 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD---_1RB1LE_1LF1LD_1RA0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD---_1LB1RE_1RF1RD_1LA0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_17 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD---_1RB1LE_1LF1LD_1RA0LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD---_1LB1RE_1RF1RD_1LA0RG_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_18 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LC_1RB1LE_1LF1LD_1RA1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0RC_1LB1RE_1RF1RD_1LA1LG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_19 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LF_1RB1LE_1LF1LD_1LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0RF_1LB1RE_1RF1RD_1RG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_20 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RC_1LE0LE_1RA0LC_---0RG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LC_1RE0RE_1LA0RC_---0LG_0RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_21 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD---_1RE0LG_1LF1LE_0RA1LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD---_1LE0RG_1RF1RE_0LA1RG_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_22 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD1LG_1LE0RA_0LF1LE_1LB1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD1RG_1RE0LA_0RF1RE_1RB1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_23 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0RF_1LE0RA_1LB1LC_---1LD_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0LF_1RE0LA_1RB1RC_---1RD_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_24 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD0LG_1RB1LE_0RE0LC_---0RA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RF_1RD0RG_1LB1RE_0LE0RC_---0LA_0RD0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
