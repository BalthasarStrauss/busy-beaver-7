(* CTL7D_324.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 324) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD---_1LA1LE_1RF1LD_0RD0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0RD---_1RA1RE_1LF1RD_0LD0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD---_1LA1LE_1RF1LD_1RF0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0RD---_1RA1RE_1LF1RD_1LF0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LB_1LA0LE_1LD1LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RB_1RA0RE_1RD1RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LB_1RE0LE_1RC1LD_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RB_1LE0RE_1LC1RD_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_---0LE_0LF1LD_1LB1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RC_---0RE_0RF1RD_1RB1LG_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_---0LE_1LC1LD_1RG0LC_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RC_---0RE_1RC1RD_1LG0RC_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_0LC0LE_0RB1LD_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RC_0RC0RE_0LB1RD_1LG---_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_0LC0LE_0RC1LD_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RC_0RC0RE_0LC1RD_1LG---_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_0LC0LE_0RF1LD_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RC_0RC0RE_0LF1RD_1LG---_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_1LE0LE_0RC1LD_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RC_1RE0RE_0LC1RD_1LG---_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_1LG0LE_0RC1LD_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RC_1RG0RE_0LC1RD_1LG---_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_1LG0LE_0RF1LD_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RC_1RG0RE_0LF1RD_1LG---_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LE_---0LE_1RF1LC_0RG0LB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RE_---0RE_1LF1RC_0LG0RB_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LF_1LA0LE_1LD1LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RF_1RA0RE_1RD1RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LF_1RE0LE_1RC1LD_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RF_1LE0RE_1LC1RD_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_15 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_1LD1LD_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_1RA0RE_1RD1RD_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_16 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_1LD1LD_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_1RA0RE_1RD1RD_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_17 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1LA0LE_1RE1LD_1RB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LD_1RA0RE_1LE1RD_1LB1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_324_18 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RG_1LC0LE_0RF0LB_0RD1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LG_1RC0RE_0LF0RB_0LD1LA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_19 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LC_---1LE_1RF0LA_1RA0RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1RC_---1RE_1LF0RA_1LA0LG_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_20 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RG_1LA1LE_1LA0LA_1RA0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1LG_1RA1RE_1RA0RA_1LA0LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_21 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0LB_1LA0LE_1LD1LD_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0RB_1RA0RE_1RD1RD_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_22 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD---_1LA1LE_1RF1LD_0RD0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD---_1RA1RE_1LF1RD_0LD0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_23 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD---_1LE0RF_1LG1LA_1LD1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD---_1RE0LF_1RG1RA_1RD1LG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_324_24 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0LA_1LE---_1LE0LF_1RG1LF_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0RA_1RE---_1RE0RF_1LG1RF_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
