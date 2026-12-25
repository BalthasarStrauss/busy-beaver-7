(* CTL7D_931.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 931) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_00 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD0RF_0LE1LE_1LA1LC_---1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0RD0LF_0RE1RE_1RA1RC_---1LG_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_01 : ~halts (TM_from_str "1RB1LB_1RC1RD_0RD0LC_1LE1RG_1LF---_0LG1LF_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0LD0RC_1RE1LG_1RF---_0RG1RF_0LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_02 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LA1LG_1RF1LE_---0LD_0RG0RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_1RA1RG_1LF1RE_---0RD_0LG0LF_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_03 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD0RD_0RG0LE_0LA0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_1RD0LD_0LG0RE_0RA0RF_1RE0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_931_04 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD0RE_1RF0LA_1LC0RE_0RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_1RD0LE_1LF0RA_1RC0LE_0LF1LG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_05 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD1RA_0RE---_1LE0LF_1RG0LG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_0LD1LA_0LE---_1RE0RF_1LG0RG_1LC0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_06 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD0RF_1LE0LD_0LF0LC_0RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1RD0LF_1RE0RD_0RF0RC_0LA1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_07 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RA_1LA---_0LG0LF_1LE1LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1LD0LA_1RA---_0RG0RF_1RE1RF_1RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_08 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RA_1LA0RG_0LD0LF_1LE1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1LD0LA_1RA0LG_0RD0RF_1RE1RF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_09 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RA_1LB1LF_1RG0LF_1RE1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1LD0LA_1RB1RF_1LG0RF_1LE1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_10 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RA_1LE---_0LG0LF_1LE1LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1LD0LA_1RE---_0RG0RF_1RE1RF_1RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_11 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RG_1LA0LF_---0LD_0LD0LC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1LD0LG_1RA0RF_---0RD_0RD0RC_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_12 : ~halts (TM_from_str "1RB1LB_1RC1RF_0LD1LD_1RE1LC_0RG1RA_0RC0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_0RD1RD_1LE1RC_0LG1LA_0LC0RC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_13 : ~halts (TM_from_str "1RB1LB_1RC1RF_0LD1LD_1RE1LC_0RG1RA_1RE0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_0RD1RD_1LE1RC_0LG1LA_1LE0RC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_14 : ~halts (TM_from_str "1RB1LB_1RC1RF_0RD0RA_0LE---_1LF1LE_0LG0LE_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_0LD0LA_0RE---_1RF1RE_0RG0RE_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_15 : ~halts (TM_from_str "1RB1LB_1RC1RF_0RD0RA_0LE1LE_0LA1LD_---0LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_0LD0LA_0RE1RE_0RA1RD_---0RG_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_16 : ~halts (TM_from_str "1RB1LB_1RC1RF_0RD0RA_1LE---_1LB0RB_0LE0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_0LD0LA_1RE---_1RB0LB_0RE0RG_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_17 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0RB_1LE0LC_0RA0LD_0LF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD0LB_1RE0RC_0LA0RD_0RF0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_18 : ~halts (TM_from_str "1RB1LB_1RC1RF_1RD0RA_1LE1RG_0RC1LF_1LC1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_1LD0LA_1RE1LG_0LC1RF_1RC1RD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_19 : ~halts (TM_from_str "1RB1LB_1RC1RG_1RD1LE_1RE---_1LF1LA_1LB0LE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_1LD1RE_1LE---_1RF1RA_1RB0RE_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_20 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0LC_0RE0LA_1RF1RC_0RG1RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_0RD0RC_0LE0RA_1LF1LC_0LG1LD_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_21 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1RD_1RE0LG_0RF0RD_1LB0RC_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_0RD1LD_1LE0RG_0LF0LD_1RB0LC_1RE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_22 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_0RE0LC_1LE0LF_1RF1RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_0LE0RC_1RE0RF_1LF1LG_0LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_23 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_0RE0LC_1LE0LF_1RF1RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_0LE0RC_1RE0RF_1LF1LG_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_931_24 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_0RA1RF_1RF1RG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_0LA1LF_1LF1LG_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
