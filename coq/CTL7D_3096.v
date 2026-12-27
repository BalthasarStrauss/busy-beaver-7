(* CTL7D_3096.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3096) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_00 : ~halts (TM_from_str "1RB1RB_1LC1RE_---1LD_1LE0LF_1RF1LG_1RB1RB_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_---1RD_1RE0RF_1LF1RG_1LB1LB_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_01 : ~halts (TM_from_str "1RB1RB_1LC1RG_1LE1RD_---0RC_1LF0LF_1RB0LE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1RE1LD_---0LC_1RF0RF_1LB0RE_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_02 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_03 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_04 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1LE_1LA0LC_1LC0RC_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD1RE_1RA0RC_1RC0LC_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_05 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RG_1RC1LE_0LF0LD_0RG0LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LG_1LC1RE_0RF0RD_0LG0RF_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_06 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0LF_0RA1LE_1LD1LG_1RD0LD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0RF_0LA1RE_1RD1RG_1LD0RD_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_07 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LD0RB_0LE0LF_1LD1RF_0LG---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1RD0LB_0RE0RF_1RD1LF_0RG---_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_08 : ~halts (TM_from_str "1RB1RC_1LC---_1RD1RA_1RE1LD_1LF0LE_0RG0LE_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LD1LA_1LE1RD_1RF0RE_0LG0RE_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_09 : ~halts (TM_from_str "1RB1RC_1LC0LC_0LD0LB_0RE0RA_1RF1RG_1LB0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RC_0RD0RB_0LE0LA_1LF1LG_1RB0LE_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_10 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LA1LB_1LB0RE_0RF1RB_0RG1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1RA1RB_1RB0LE_0LF1LB_0LG1RG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_11 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RD1RA_1RE1RG_1LF1LE_0RD0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LD1LA_1LE1LG_1RF1RE_0LD0RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_12 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RE0LD_0LE0RF_1LC1LD_1RB1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LE0RD_0RE0LF_1RC1RD_1LB1RG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_13 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA1LD_0LE0RF_1RC1LD_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0LA1RD_0RE0LF_1LC1RD_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_14 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA1LD_0LE0RF_1RC1LD_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0LA1RD_0RE0LF_1LC1RD_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3096_15 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_1LE0LD_1RB0RG_1RA0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_1RE0RD_1LB0LG_1LA0LE_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_16 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RE0LD_0LB1LE_1RD0RF_1RG0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LE0RD_0RB1RE_1LD0LF_1LG0RB_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_17 : ~halts (TM_from_str "1RB1RC_1LC1RF_0RG1LD_1LE0LE_1RF1LD_0RD0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_0LG1RD_1RE0RE_1LF1RD_0LD0LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3096_18 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LB_0LG0LE_---1LA_0RA0LD_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RB_0RG0RE_---1RA_0LA0RD_1RA1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_19 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RF_1LE0RG_1LB0LB_1RC---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LF_1RE0LG_1RB0RB_1LC---_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_20 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_1LG1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_1RG1RE_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_21 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0LF_0LA1LE_0LC0LB_---0RG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0RF_0RA1RE_0RC0RB_---0LG_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_22 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RE0LE_1LB0LD_1RA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LE0RE_1RB0RD_1LA1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_23 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RF_1RA0LE_0RC0LD_0LF0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LF_1LA0RE_0LC0RD_0RF0LD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3096_24 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1LF_1RE0RG_1LC0RA_0RA0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0RD1RF_1LE0LG_1RC0LA_0LA0RG_1RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
