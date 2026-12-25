(* CTL7D_507.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 507) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_00 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RD_1LA1LC_1RA1RF_---0RA_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LD_1RA1RC_1LA1LF_---0LA_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_01 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1RB_1LF1LE_0RC1LA_1RD---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1LB_1RF1RE_0LC1RA_1LD---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_02 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1RE_1LF0RC_0RD0RA_0LA0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1LE_1RF0LC_0LD0LA_0RA0RC_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_03 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD1LA_1LE0LF_1RB0LD_1LB1LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD1RA_1RE0RF_1LB0RD_1RB1RD_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_04 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD1RB_1LE1LD_1RA0LF_---1LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD1LB_1RE1RD_1LA0RF_---1RG_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0LC_1RF1LE_0LC1LC_1RF1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0RC_1LF1RE_0RC1RC_1LF1LA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0LC_1RF1LE_1RE1LC_1RF1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0RC_1LF1RE_1LE1RC_1LF1LA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RA_1RA1LE_---1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LA_1LA1RE_---1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1RA_0RE0LE_1LA1LE_1LC0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD1LA_0LE0RE_1RA1RE_1RC0RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0LE_1LE0RA_1RB0LE_1LF1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD0RE_1RE0LA_1LB0RE_1RF1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0LF_0RE---_1RF1RC_1LA0LC_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD0RF_0LE---_1LF1LC_1RA0RC_0RF1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_11 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LC_1LF1LE_1RC1LD_0RB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RC_1RF1RE_1LC1RD_0LB1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_507_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LE_1LA0LC_0LD0LF_0RB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RE_1RA0RC_0RD0RF_0LB0LA_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_0LE0LC_0LA0LF_1LC1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LB_0RE0RC_0RA0RF_1RC1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_1RE1LD_0LA1LF_1RB0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_1LE1RD_0RA1RF_1LB0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_15 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_1RE1LD_1RE1LF_1RB0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_1LE1RD_1LE1RF_1LB0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_16 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LB_1LA0LE_1LD0LD_1RC0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RB_1RA0RE_1RD0RD_1LC0LD_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_17 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_1LE0LD_0LF1LG_1RA1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LB_1RE0RD_0RF1RG_1LA1LF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_507_18 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_1RC1LE_0LA0LD_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LB_1LC1RE_0RA0RD_1LG1LA_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_19 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD---_0RE0LF_1LF1RA_1RD1LA_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD---_0LE0RF_1RF1LA_1LD1RA_0RD1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_20 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD---_1LE0RG_0LB1LF_1RA0LD_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD---_1RE0LG_0RB1RF_1LA0RD_0LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_21 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD0RG_1LE---_1LG0RB_1RE0RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD0LG_1RE---_1RG0LB_1LE0LG_1RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_22 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD1LF_1LE---_0LF1LE_1RA1LA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD1RF_1RE---_0RF1RE_1LA1RA_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_23 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD1RF_0RE---_1LA0LC_0LG0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD1LF_0LE---_1RA0RC_0RG0LA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_507_24 : ~halts (TM_from_str "1RB0LG_1RC0RG_0RD0RE_1LE1RG_1RF0LA_---0LD_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_0LD0LE_1RE1LG_1LF0RA_---0RD_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
