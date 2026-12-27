(* CTL7D_5954.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5954) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_00 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA0RD_1LE0LD_1RA0LD_0RG---_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA0LD_1RE0RD_1LA0RD_0LG---_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_01 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RE1LD_1LB0LD_0RD1RE_0RG1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_0LE1RD_1RB0RD_0LD1LE_0LG1LD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_02 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD0LB_1RE0RC_0RA1RE_1RE---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD0RB_1LE0LC_0LA1LE_1LE---_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_03 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RA1LD_0LC1LC_---0LF_1RG0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0LA1RD_0RC1RC_---0RF_1LG0RB_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_1LE0RE_1LF0LG_1LA0RF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---1RD_1RE0LE_1RF0RG_1RA0LF_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_1LE1LB_1RB0RB_0LD0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---1RD_1RE1RB_1LB0LB_0RD0RG_1RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_06 : ~halts (TM_from_str "1RB0RG_0LC0LD_0RA1LB_1LC1LE_1RF1LG_1RC0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_0LA1RB_1RC1RE_1LF1RG_1LC0LE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_07 : ~halts (TM_from_str "1RB0RG_0LC1RG_1RE0LD_0LE---_1LF1LB_1LA0LE_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LG_1LE0RD_0RE---_1RF1RB_1RA0RE_0LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_08 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0RB_1LD1LE_0LE1RF_0RA---_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0LB_1RD1RE_0RE1LF_0LA---_1RB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_09 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_0LD1RA_0RB0RF_1LF0RA_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_0RD1LA_0LB0LF_1RF0LA_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_10 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1LE0LF_---0LA_0LA1LA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_1RE0RF_---0RA_0RA1RA_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5954_11 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RA_0LE1RF_0RB1LE_---0LC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD1LA_0RE1LF_0LB1RE_---0RC_1LF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_12 : ~halts (TM_from_str "1RB0RG_0RC1LE_0RD1RC_1LA0RF_1LD0LB_1LF0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_0LD1LC_1RA0LF_1RD0RB_1RF0RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5954_13 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0RB1LD_0LD1RF_---0LC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD1LA_0LB1RD_0RD1LF_---0RC_1LF0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_0RF1LD_0RB---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_0LF1RD_0LB---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_15 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD0LC_1LE1RF_1LF0RE_1RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD0RC_1RE1LF_1RF0LE_1LB1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5954_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RF0LD_1RE0LC_1LB1RA_1LC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LF0RD_1LE0RC_1RB1LA_1RC0LE_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_17 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LA0LD_1LE1LC_0RF0LG_1LD1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RA0RD_1RE1RC_0LF0RG_1RD1LF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_18 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LA0LD_1LE1RC_1LF---_0LC0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1RA0RD_1RE1LC_1RF---_0RC0RE_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_19 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_0RA1LD_1RA1RF_1RB0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD1RC_0LA1RD_1LA1LF_1LB0LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_20 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0LB0RC_0RA1RE_0LC0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_0RB0LC_0LA1LE_0RC0RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_21 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RE_---1LB_---0LF_0RA1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LE_---1RB_---0RF_0LA1RF_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_22 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LE_1LE1RA_1LC1LF_1RB0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0RE_1RE1LA_1RC1RF_1LB0LC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_23 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0RC_1LE0LF_1RE0LD_0RG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD0LC_1RE0RF_1LE0RD_0LG1RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5954_24 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RB_0RA0RE_0LC1LF_0LE0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0LB_0LA0LE_0RC1RF_0RE0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
