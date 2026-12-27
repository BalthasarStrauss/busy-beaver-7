(* CTL7D_3646.v — 22 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3646) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_00 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RA0LD_1RE0LB_1LB---_1RC1LF_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LA0RD_1LE0RB_1RB---_1LC1RF_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE1LD_1LC0RC_0LF0LC_1LA---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE1RD_1RC0LC_0RF0RC_1RA---_0LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LB_1RE0LC_0RF---_0RC0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RB_1LE0RC_0LF---_0LC0LA_0LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LB_0RA0RE_0RF---_1RB1LF_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RB_0LA0LE_0LF---_1LB1RF_0RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LD_1RE0RF_1RA1RB_0LC0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE1RD_1LE0LF_1LA1LB_0RC0RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF1LD_0RE0LE_1RB0LB_1RB1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RF1RD_0LE0RE_1LB0RB_1LB1LA_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LE0LD_0LB0LC_1RE0RF_1RA0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RE0RD_0RB0RC_1LE0LF_1LA0LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_0LC0LF_1RA1RE_1RC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE0RD_0RC0RF_1LA1LE_1LC1RD_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_08 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_1RF1RE_1LA---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_1LF1LE_1RA---_0RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LF0LD_0RE1LF_1LB---_0RA0LC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RF0RD_0LE1RF_1RB---_0LA0RC_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_10 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0LA_1RF0LD_---0RA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0RA_1LF0RD_---0LA_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_11 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1LE0LA_1RF0LD_0RA1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1RE0RA_1LF0RD_0LA1LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD0RD_1RA0RE_0LF0LC_1LD0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD0LD_1LA0LE_0RF0RC_1RD0LB_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_0LE0LD_1LF1LE_1RA0LC_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---0RD_0RE0RD_1RF1RE_1LA0RC_0LF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_1LE0LC_1RF0LA_0RB0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0RD_1RE0RC_1LF0RA_0LB0LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_15 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LD_0LE1LC_1RF0LD_0RE1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RD_0RE1RC_1LF0RD_0LE1LA_0LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_16 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD1LG_0RE0LD_1LF1RA_0LC---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD1RG_0LE0RD_1RF1LA_0RC---_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_17 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RG_1LB---_1RA1LF_1LB1LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LG_1RB---_1LA1RF_1RB1RA_1RE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_18 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0LD_1RE0LB_1LF1RA_1RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD0RD_1LE0RB_1RF1LA_1LG1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3646_19 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_1RE0LD_0RF0RA_0LF1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_1LE0RD_0LF0LA_0RF1RD_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_20 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD0RA_1LE1RF_1LG0LD_0LE---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1LD0LA_1RE1LF_1RG0RD_0RE---_1RB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3646_21 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD1RG_0LE0LD_1RF1LC_1RE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD1LG_0RE0RD_1LF1RC_1LE---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
