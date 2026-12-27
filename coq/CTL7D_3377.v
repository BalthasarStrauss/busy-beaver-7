(* CTL7D_3377.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3377) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_00 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_02 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD0RA_1RE0RE_1LF1LA_1LA0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD0LA_1LE0LE_1RF1RA_1RA0RE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_03 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0RA_1LE0LC_1LF0LF_1RC0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD0LA_1RE0RC_1RF0RF_1LC0RE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3377_04 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB0LD_0LE1LD_1LC1RF_1RE0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB0RD_0RE1RD_1RC1LF_1LE0LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_05 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---1RB_0LA1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---1LB_0RA1LA_1RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_06 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LG_1LE1LD_0RA0LF_1RC0LE_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RG_1RE1RD_0LA0RF_1LC0RE_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_07 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RE_1LE0RA_1RC1LF_0LA1LD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LE_1RE0LA_1LC1RF_0RA1RD_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_08 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1LF_0LE---_0RB1LC_1RA0LA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1RF_0RE---_0LB1RC_1LA0RA_1RE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_09 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD1RA_1LB0LE_0LD0LF_1LD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD1LA_1RB0RE_0RD0RF_1RD0LA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0RC_0LE---_0LC1LF_1LA0LD_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0LC_0RE---_0RC1RF_1RA0RD_0LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_11 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1LF_1LE0LC_1RA0RF_0LC1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD1RF_1RE0RC_1LA0LF_0RC1RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_12 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LC0LD_1RB1LD_1RF0LC_---1RA_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RC0RD_1LB1RD_1LF0RC_---1LA_0RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_13 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0RA_1LE1RB_1RB0LF_1LE0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0LA_1RE1LB_1LB0RF_1RE0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_14 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RE0RD_1RC0LF_1LF0RA_1LD0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_1LE0LD_1LC0RF_1RF0LA_1RD0RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LB_1RE0LC_1RF1RD_1LD0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RB_1LE0RC_1LF1LD_1RD0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA1LD_1LE0LB_0LF0LG_0RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LA1RD_1RE0RB_0RF0RG_0LA0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_17 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RD0LB_1LB1RE_0RF1RA_---1LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1LD0RB_1RB1LE_0LF1LA_---1RD_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_18 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0RB_1RF1LE_1RF0LE_0RA---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0LB_1LF1RE_1LF0RE_0LA---_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_19 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1LD_0LE1LD_1RF0LE_0RA---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE1RD_0RE1RD_1LF0RE_0LA---_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_20 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1LE1LD_1LF0RG_1RB---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1RE1RD_1RF0LG_1LB---_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_21 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_0LE0LD_0RF1RA_1RF0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_0RE0RD_0LF1LA_1LF0LB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_22 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RB_0LB0LF_0LB0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LB_0RB0RF_0RB0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_23 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RD0LB_1RE0RC_1RA1LF_0LE1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0LD0RB_1LE0LC_1LA1RF_0RE1RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3377_24 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RA1LD_1LE0LC_1RF0RF_1RA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LA1RD_1RE0RC_1LF0LF_1LA0RD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
