(* CTL7D_077.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 77) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_00 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD0LB_1RE1RC_1RF1RG_1LA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD0RB_1LE1LC_1LF1LG_1RA0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1RG_0LB---_1RG1LF_1LB1LA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD1LG_0RB---_1LG1RF_1RB1RA_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_02 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0LG_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0RG_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_03 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RA_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD0LA_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_04 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD---_0RE1RD_1LF0RA_1LA0RF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD---_0LE1LD_1RF0LA_1RA0LF_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_05 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD---_0RE1RD_1LF0RA_1LA0RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD---_0LE1LD_1RF0LA_1RA0LG_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_06 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0LG_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD0RG_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_07 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RC_1LA0LE_0LG1LD_---1LE_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LC_1RA0RE_0RG1RD_---1RE_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB---_1LF1RE_1RF0RA_1LG0RD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RB---_1RF1LE_1LF0LA_1RG0LD_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_09 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD0RB_1LB1LD_1RG0LA_1RA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_0RD0LB_1RB1RD_1LG0RA_1LA0RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_10 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RB_1LE1RC_0LA0LE_1LE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD1LB_1RE1LC_0RA0RE_1RE0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_11 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD---_0LE0LD_1RE0RA_1LD0RG_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD---_0RE0RD_1LE0LA_1RD0LG_1LG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LB_1LE1RC_0LA0LE_1LE0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0RB_1RE1LC_0RA0RE_1RE0LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LC_1LE0RA_1LA1RB_0LA0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1RC_1RE0LA_1RA1LB_0RA0RC_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE1RC_0LA0LE_1LE0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LB_1RE1LC_0RA0RE_1RE0LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE1RC_0LA0LE_1LE0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LB_1RE1LC_0RA0RE_1RE0LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_16 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE1RC_0LA0LE_1LE0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LB_1RE1LC_0RA0RE_1RE0LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_17 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_0LF0LE_0LA0LD_1RD1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_0RF0RE_0RA0RD_1LD1RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1RB_0LE0LD_1RE0LF_1RA0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD1LB_0RE0RD_1LE0RF_1LA0LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_19 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RE_1LE0RB_1RC0LA_0RF1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD1LE_1RE0LB_1LC0RA_0LF1RA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_20 : ~halts (TM_from_str "1RB0LG_0LC---_1LE1LD_0LE1LG_1RF0LC_1RA0RG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE1RD_0RE1RG_1LF0RC_1LA0LG_1LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_21 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LC_1LE0RC_1RC0LF_1LA1RB_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LD1RC_1RE0LC_1LC0RF_1RA1LB_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_22 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1RE0LB_0RC0RD_1LA0LD_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1LE0RB_0LC0LD_1RA0RD_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_23 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1RE0LB_0RC0RD_1LA0LD_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1LE0RB_0LC0LD_1RA0RD_1RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_077_24 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RD1LB_1RE0RD_0LF0RC_1LC1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LD1RB_1LE0LD_0RF0LC_1RC1RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
