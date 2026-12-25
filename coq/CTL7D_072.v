(* CTL7D_072.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 72) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_00 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD0RA_0LE1LF_1RA0LC_0RE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1RD0LA_0RE1RF_1LA0RC_0LE1LG_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_01 : ~halts (TM_from_str "1RB0LF_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_02 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD0LA_1LC1RE_1RD1RA_1LG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD0RA_1RC1LE_1LD1LA_1RG1RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_03 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RF_1RB0LG_---0LA_1RC0RC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD1LF_1LB0RG_---0RA_1LC0LC_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_04 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0LA_1LC1RE_1RD1RA_0LG1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD0RA_1RC1LE_1LD1LA_0RG1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_05 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0LG_0RE0RF_1LF---_1RA1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD0RG_0LE0LF_1RF---_1LA1RC_1RA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_06 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0LG_1RE0RF_0LF---_1RA1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD0RG_1LE0LF_0RF---_1LA1RC_1RA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0LG_1RE0RF_1LF---_1RA1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD0RG_1LE0LF_1RF---_1LA1RC_1RA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_08 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE0LG_0RC1LA_0LD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE0RG_0LC1RA_0RD1RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_09 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD---_1LE0RF_0LE1LA_1RG1LF_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD---_1RE0LF_0RE1RA_1LG1RF_0LB0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_10 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1LE_1RE1RA_1LA0RD_1LG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1RE_1LE1LA_1RA0LD_1RG1RC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD0RG_1LE0RA_0LA1LE_1LD1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1LD0LG_1RE0LA_0RA1RE_1RD1LD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_12 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD0RG_1LE0RA_0LA1RA_1LD0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1LD0LG_1RE0LA_0RA1LA_1RD0LF_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_13 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD0RG_1RE0RA_0LA1LE_1LD0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1LD0LG_1LE0LA_0RA1RE_1RD0LF_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_14 : ~halts (TM_from_str "1RB0LF_0RC1RD_1RD1RD_1RE0LD_1LA0RG_1LB1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1LD1LD_1LE0RD_1RA0LG_1RB1RF_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_15 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD0LC_1RE0LG_1LA0RA_1LE1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD0RC_1LE0RG_1RA0LA_1RE1RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_16 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD0LG_1RE---_1LA0RA_1LE1LC_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD0RG_1LE---_1RA0LA_1RE1RC_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_17 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD1RE_1LB0LG_1LA0RA_1LE1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD1LE_1RB0RG_1RA0LA_1RE1RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_18 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD1RE_1LD0LE_1RA0RA_0RG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD1LE_1RD0RE_1LA0LA_0LG0RA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_19 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD1RG_1LE0RF_1LA1RE_0RC0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD1LG_1RE0LF_1RA1LE_0LC0RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_20 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_1LE1LA_1RF0RA_1LD0RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_1RE1RA_1LF0LA_1RD0LG_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_21 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD0LC_1RE---_1LA0RA_1LE0LB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD0RC_1LE---_1RA0LA_1RE0RB_1LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_22 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RE_1LB---_1LA0RA_1LE0LB_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LE_1RB---_1RA0LA_1RE0RB_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_23 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RE_1LB---_1LA0RA_1LE0LB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LE_1RB---_1RA0LA_1RE0RB_1LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_072_24 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RE_1RE---_1LA0RA_1LE0LB_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LE_1LE---_1RA0LA_1RE0RB_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
