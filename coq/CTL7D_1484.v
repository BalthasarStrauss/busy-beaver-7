(* CTL7D_1484.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1484) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_00 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RE1RD_1LD0LB_1RA1RF_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LE1LD_1RD0RB_1LA1LF_1LG0LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_01 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RE1RD_1LG0LB_1RA1RF_0RE0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LE1LD_1RG0RB_1LA1LF_0LE0LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_02 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RG0RD_---0LE_1LF1RA_0RE0LB_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LG0LD_---0RE_1RF1LA_0LE0RB_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_03 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RG1LD_0LE0LE_1LF1LD_1LB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LG1RD_0RE0RE_1RF1RD_1RB0LA_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_04 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RG1LD_0LE0RC_1LF1LD_1LB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LG1RD_0RE0LC_1RF1RD_1RB0LA_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_05 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RG1LD_0LE0RE_1LF1LD_1LB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LG1RD_0RE0LE_1RF1RD_1RB0LA_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_06 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RG1LD_1RC0LE_1LF1LD_1LB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LG1RD_1LC0RE_1RF1RD_1RB0LA_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_07 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RG1LD_1RE0LE_1LF1LD_1LB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LG1RD_1LE0RE_1RF1RD_1RB0LA_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_08 : ~halts (TM_from_str "1RB1RC_1LC1LE_1LD0LB_0RB0LC_0RF1RG_0RA1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_1RD0RB_0LB0RC_0LF1LG_0LA1LE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_09 : ~halts (TM_from_str "1RB1RC_1LC1LE_1LD1RD_0RF0LE_0LG0LC_1RC1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_1RD1LD_0LF0RE_0RG0RC_1LC1LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_10 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RD0LB_0RA0LA_1LF0LG_---0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_1LD0RB_0LA0RA_1RF0RG_---0RG_0LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1484_11 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RF0RD_---1RE_1LB0LB_1LC1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_1LF0LD_---1LE_1RB0RB_1RC1LG_1LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_12 : ~halts (TM_from_str "1RB1RC_1LC1LF_---1LD_1LE0LG_1LA0LG_0RA1RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_---1RD_1RE0RG_1RA0RG_0LA1LF_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_13 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RD0LB_0LF0RE_1RC---_1RA0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_0LD0RB_0RF0LE_1LC---_1LA0RG_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_14 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RD0LB_1RA0RE_0LD1RG_0LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_0LD0RB_1LA0LE_0RD1LG_0RC0RA_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_15 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RG1RD_---1RE_1LB0LA_0LB1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_0LG1LD_---1LE_1RB0RA_0RB1RF_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_16 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RG1RD_---1RE_1LF0RG_0LB1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_0LG1LD_---1LE_1RF0LG_0RB1RF_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_17 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RG1RD_---1RE_1RF0RG_0LB1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_0LG1LD_---1LE_1LF0LG_0RB1RF_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_18 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LF1RD_0RG0LE_---0RB_1LD0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_1RF1LD_0LG0RE_---0LB_1RD0RB_0LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_19 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LF1RD_0RG1LE_---1LF_1LD0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_1RF1LD_0LG1RE_---1RF_1RD0RB_0LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_20 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RD0LB_1RF0RE_1RA---_1RA0RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_1LD0RB_1LF0LE_1LA---_1LA0LG_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_21 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RD1RD_0RG1LE_---1LF_1LD0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_1LD1LD_0LG1RE_---1RF_1RD0RB_0LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1484_22 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RE0RD_0LG1RE_0LB1RA_0LD1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_1LE0LD_0RG1LE_0RB1LA_0RD1RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1484_23 : ~halts (TM_from_str "1RB1RC_1LC1LG_0RD1LB_---1RE_0RG0RF_0RA1RF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_0LD1RB_---1LE_0LG0LF_0LA1LF_1LB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1484_24 : ~halts (TM_from_str "1RB1RC_1LC1LG_0RE1LD_1LB0LD_0RB1RF_1LF0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_0LE1RD_1RB0RD_0LB1LF_1RF0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
