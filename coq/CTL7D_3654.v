(* CTL7D_3654.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3654) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_1LB0RB_1RF1RG_---0LA_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1RA0LD_1RB0LB_1LF1LG_---0RA_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_01 : ~halts (TM_from_str "1RB0LD_0LC1LC_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RC_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_02 : ~halts (TM_from_str "1RB0LD_0LC1LE_1LE0RD_1LB---_1RF0RA_1RG1RE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RE_1RE0LD_1RB---_1LF0LA_1LG1LE_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_03 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LE1LD_1RA1LC_0LD0RC_---1RG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RF_1RE1RD_1LA1RC_0RD0LC_---1LG_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3654_04 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LF1RD_1LA0LD_1RF---_0RG0LB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RF1LD_1RA0RD_1LF---_0LG0RB_1LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_05 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LG1RD_1LE1LD_1RF0LE_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RG1LD_1RE1RD_1LF0RE_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_06 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RG_1LD0LE_0LF0RD_0RA0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD1LG_1RD0RE_0RF0LD_0LA0RF_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_07 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LC1RD_0RE0LA_0LF0RG_1RA1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1RC1LD_0LE0RA_0RF0LG_1LA1RA_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_08 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RE_1LB1LD_1RG0RF_0LE1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LE_1RB1RD_1LG0LF_0RE1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_09 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RG_1LA0LA_1RA0RF_1RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LG_1RA0RA_1LA0LF_1LE0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_10 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LA_1LE0LF_1LF0LA_0RE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RA_1RE0RF_1RF0RA_0LE1RG_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_11 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD0RA_1LE0RF_0LA0LD_0RD0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1LD0LA_1RE0LF_0RA0RD_0LD0LG_1RF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_12 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD1RD_1RE1LG_1LF0LB_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1LD1LD_1LE1RG_1RF0RB_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_13 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0LA_0LF1RG_1RE0RA_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0RA_0RF1LG_1LE0LA_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_14 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA1RF_1RB0RF_0LG0LD_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA1LF_1LB0LF_0RG0RD_0RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_15 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1LB0LA_0RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1RB0RA_0LG0LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_16 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RF0LA_0RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LF0RA_0LG0LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_17 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LB0LD_0LE0RE_0RA1LF_1LD1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RB0RD_0RE0LE_0LA1RF_1RD1RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_18 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0LF_1LE1LG_---0LF_1LA0LA_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0RF_1RE1RG_---0RF_1RA0RA_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_19 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD1RE_1LA0LA_---1RF_1LF0RG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD1LE_1RA0RA_---1LF_1RF0LG_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_20 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA0LA_0RG0RF_1RB0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA0RA_0LG0LF_1LB0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_21 : ~halts (TM_from_str "1RB0LD_0RC1LE_0RD0RA_1LE0LG_0LF0LA_1RD0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_0LD0LA_1RE0RG_0RF0RA_1LD0RE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_22 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD0LB_0RE1LG_1LA0LB_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1LD0RB_0LE1RG_1RA0RB_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_23 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD0LB_0RE1LG_1LA1LB_0LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1LD0RB_0LE1RG_1RA1RB_0RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3654_24 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_0RD1LE_1LF1RA_1RC0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_0LD1RE_1RF1LA_1LC0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
