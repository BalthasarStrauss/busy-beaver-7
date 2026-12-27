(* CTL7D_4655.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4655) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_00 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LC_0LE0RA_1RC0LF_1LG1LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RC_0RE0LA_1LC0RF_1RG1RF_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LE0RB_1RG0LF_0LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RE0LB_1LG0RF_0RB0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_02 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LF_1RE0RG_1LC0RD_0LF1RC_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RF_1LE0LG_1RC0LD_0RF1LC_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_03 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0RB_---1LE_1RA1LF_1LG1LC_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD0LB_---1RE_1LA1RF_1RG1RC_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1RD1RA_1LB0RE_1RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RB0RD_1LD1LA_1RB0LE_1LG1LB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4655_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0RE0LF_1LF1RE_1LC1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0LE0RF_1RF1LE_1RC1RD_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1RD_1LC0RD_0LC0LF_1RA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1LD_1RC0LD_0RC0RF_1LA1LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RF_1LC0LE_1LC1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE0LF_1RC0RE_1RC1LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_08 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RE_1LE0LD_0LF1LE_1RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LE_1RE0RD_0RF1RE_1LA1LF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_09 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LC0RD_0RC0LE_1LE0LF_1RA1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RC0LD_0LC0RE_1RE0RF_1LA1LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RB0LE_1LG0LF_1RB1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LB0RE_1RG0RF_1LB1RD_---0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_11 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0LF_1RE1RB_1LA---_1RG1LF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD0RF_1LE1LB_1RA---_1LG1RF_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_12 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA---_1RF0LE_1RE0LA_0RG0RF_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0RA---_1LF0RE_1LE0RA_0LG0LF_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_13 : ~halts (TM_from_str "1RB1LB_1LC0LA_0LG0LD_0RE1LF_1RF1RE_1RB0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0RG0RD_0LE1RF_1LF1LE_1LB0LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_14 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RE0RD_1LA1RD_0RB1RF_0RG1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LE0LD_1RA1LD_0LB1LF_0LG1LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_15 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RE0RD_1LA1RD_1RF1RE_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LE0LD_1RA1LD_1LF1LE_1LA0LG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_16 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0RE1RG_---0RF_1LF1RD_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0LE1LG_---0LF_1RF1LD_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_17 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_0RA0LE_1LB1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_0LA0RE_1RB1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_18 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_0RA1RB_1LB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_0LA1LB_1RB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_19 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1RE0LB_0RG0RF_0LG1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1LE0RB_0LG0LF_0RG1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_20 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1RE0LB_0RG0RF_1RB1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1LE0RB_0LG0LF_1LB1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4655_21 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RF_0LA0RE_0LG0LB_1LE1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LF_0RA0LE_0RG0RB_1RE1LF_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_22 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_0LE0LA_0LC0LG_0RF1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_0RE0RA_0RC0RG_0LF1LB_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_23 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD1RC_0RC1LB_0RF0LD_---1RG_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD1LC_0LC1RB_0LF0RD_---1LG_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4655_24 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RE_1LA1LF_1RD0LG_---0LD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LE_1RA1RF_1LD0RG_---0RD_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
