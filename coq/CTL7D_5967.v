(* CTL7D_5967.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5967) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RF_0RA0LE_0LG0LC_0RB1RC_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LF_0LA0RE_0RG0RC_0LB1LC_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_01 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LE_0RA1LE_1LC0LC_0RB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RE_0LA1RE_1RC0RC_0LB0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_02 : ~halts (TM_from_str "1RB0RG_0LC---_1RD0RD_0RE0LG_1LF1RE_1LB1LD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1LD0LD_0LE0RG_1RF1LE_1RB1RD_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5967_03 : ~halts (TM_from_str "1RB0RG_0LC0LA_0RA1LD_1RE0LF_1LF1RD_1RA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_0LA1RD_1LE0RF_1RF1LD_1LA0RF_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_04 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RD0LB_1RE---_1LF1RG_0RA0LB_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LD0RB_1LE---_1RF1LG_0LA0RB_0LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_05 : ~halts (TM_from_str "1RB0RG_0LC0LF_0LD1LB_0LE---_1LF1RE_0RG1LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_0RD1RB_0RE---_1RF1LE_0LG1RC_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_06 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LD1RE_0LE1RA_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RD1LE_0RE1LA_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_07 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LD1RE_1RB---_1LF0RA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RD1LE_1LB---_1RF0LA_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LB0LF_0RF0RE_1RB---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RB0RF_0LF0LE_1LB---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_09 : ~halts (TM_from_str "1RB0RG_1LC1LA_0RE1LD_1LB0LD_0LF1RE_---1RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_0LE1RD_1RB0RD_0RF1LE_---1LG_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_10 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RE0LD_1LA1LB_---0RF_0LF1RA_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LE0RD_1RA1RB_---0LF_0RF1LA_1LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_11 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RE1LD_1LB1LG_0RB0LF_---0RA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1LE1RD_1RB1RG_0LB0RF_---0LA_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_0RA1LD_1RA1RF_1LA0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD1RC_0LA1RD_1LA1LF_1RA0LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LB0LD_0LE1LF_0RF1LE_1RA0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RB0RD_0RE1RF_0LF1RE_1LA0LC_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_14 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0RC_1LE1RA_0LF0LB_0RA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD0LC_1RE1LA_0RF0RB_0LA0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_15 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LF1LD_1LE0LG_1RF0RA_---1RE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_1RF1RD_1RE0RG_1LF0LA_---1LE_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_16 : ~halts (TM_from_str "1RB1LB_1LC---_1RG0LD_1LE0LA_1LF0LG_0RG1RC_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1LG0RD_1RE0RA_1RF0RG_0LG1LC_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_17 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LA1RD_1LE0RE_1RC0RE_1LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RA1LD_1RE0LE_1LC0LE_1RG0RB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_18 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LG0LD_1RE0LB_0RE0RF_1RA---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LB_0RG0RD_1LE0RB_0LE0LF_1LA---_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_19 : ~halts (TM_from_str "1RB1LB_1LC0RF_0RF0LD_1RD1LE_0RG0LF_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_0LF0RD_1LD1RE_0LG0RF_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_20 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA1RA_1RF0LB_1LG0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_---1RD_1RA1LA_1LF0RB_1RG0LE_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_21 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1LA_1LG0RE_---0RF_0RD0LC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1RA_1RG0LE_---0LF_0LD0RC_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_22 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1LA1LF_1LB0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_---0RE_1RA1RF_1RB0RG_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_23 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LF0LE_1LG0LD_1LG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RF0RE_1RG0RD_1RG---_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5967_24 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_0RE0LC_1RF1RE_1RA1LA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LG_0LE0RC_1LF1LE_1LA1RA_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
