(* CTL7D_654.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 654) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_00 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LB1LD_1RA0LF_1RD1RE_---1LB_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RB1RD_1LA0RF_1LD1LE_---1RB_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_01 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LB_1RA1LE_1LB0RF_1RA1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RB_1LA1RE_1RB0LF_1LA1RF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_02 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD1LB_0RE1RA_1RF1RD_0LD---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD1RB_0LE1LA_1LF1LD_0RD---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_03 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_04 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0RD_1LB1RE_0RF0LB_1LG0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0LD_1RB1LE_0LF0RB_1RG0LC_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_654_05 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RD0LC_0LA1RF_0LB---_0RG0RF_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LD0RC_0RA1LF_0RB---_0LG0LF_1RE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_06 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RF1LD_0RE0LB_---1RC_1RA0RD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LF1RD_0LE0RB_---1LC_1LA0LD_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LE0LF_1LF0LD_1RG1RD_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_1RE0RF_1RF0RD_1LG1LD_0LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_---1LD_1RB1LG_1RF1RD_0LC0LD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---1RD_1LB1RG_1LF1LD_0RC0RD_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_09 : ~halts (TM_from_str "1RB0RE_1LC1RA_---1RD_0LB1LE_0LF1LF_1RG0LA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---1LD_0RB1RE_0RF1RF_1LG0RA_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_---1RD_1RB1LE_0LF1LF_1RG0LA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---1LD_1LB1RE_0RF1RF_1LG0RA_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RD1LB_0RF1RG_0LA---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LD1RB_0LF1LG_0RA---_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RD1LE_1RF0RB_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LD1RE_1LF0LB_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LB_0RA0LC_1RF0LF_0RG---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RB_0LA0RC_1LF0RF_0LG---_0LC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LB_0RA0LC_1RF0RC_0RG---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RB_0LA0RC_1LF0LC_0LG---_0LC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LB_0RA0LC_1RF1LD_0RD1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RB_0LA0RC_1LF1RD_0LD1LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_16 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA0LF_0RF1RB_1LG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA0RF_0LF1LB_1RG0RA_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA0LG_1RF0LD_0LB1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA0RG_1LF0RD_0RB1RC_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA0LG_1RF1RB_0LB0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA0RG_1LF1LB_0RB0RE_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA0LG_1RF1RB_0LB1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA0RG_1LF1LB_0RB1LC_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_0RF0LG_1RB---_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_0LF0RG_1LB---_0LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_0RF0LG_1RB---_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_0LF0RG_1LB---_0LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RA0LD_1LA1LE_1LC0LF_0LC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LA0RD_1RA1RE_1RC0RF_0RC0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RA0LD_1LA1LE_1LC0LF_0LC0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LA0RD_1RA1RE_1RC0RF_0RC0RG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_654_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RA0LD_1LA1LE_1LG0LF_0LC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LA0RD_1RA1RE_1RG0RF_0RC0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
