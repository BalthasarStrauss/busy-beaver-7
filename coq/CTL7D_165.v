(* CTL7D_165.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 165) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_00 : ~halts (TM_from_str "1RB1RE_1RC0LB_0LD0RF_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0RD0LF_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_01 : ~halts (TM_from_str "1RB1RE_1RC0LB_0LD0RG_1LE1LD_1RF1RB_---1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0RD0LG_1RE1RD_1LF1LB_---1RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_02 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RF_0LB0LE_0RA0LD_1LE1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0LF_0RB0RE_0LA0RD_1RE1LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_03 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LG_1LC0LE_1RF1LE_0RA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD1RG_1RC0RE_1LF1RE_0LA0LD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_04 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1RG_1LD0LE_1RF1LE_0RA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD1LG_1RD0RE_1LF1RE_0LA0LD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_05 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD0LA_1RG0RA_0LF1LE_0LC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD0RA_1LG0LA_0RF1RE_0RC1RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_06 : ~halts (TM_from_str "1RB1RE_1RC0LE_0RD0LB_1LB1RG_1RD0LF_1RB1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_0LD0RB_1RB1LG_1LD0RF_1LB1RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_165_07 : ~halts (TM_from_str "1RB1RE_1RC0LF_0LD---_1RE1LD_0RF1LF_1RA0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_0RD---_1LE1RD_0LF1RF_1LA0RG_1RF0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_08 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_1RA1LE_0RG0LD_1RA0LB_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_1LA1RE_0LG0RD_1LA0RB_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_09 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RA_1LE0LD_1RB0LB_0LG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LA_1RE0RD_1LB0RB_0RG1LF_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_10 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RA_1LE0LD_1RB0LB_1LG1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LA_1RE0RD_1LB0RB_1RG1RB_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_11 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RG_1LC0LE_1RF1LE_0RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LG_1RC0RE_1LF1RE_0LA0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_12 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RG_1LD0LE_1RF1LE_0RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LG_1RD0RE_1LF1RE_0LA0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_13 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD---_1LC0LE_1RF1LE_0RA0RD_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD---_1RC0RE_1LF1RE_0LA0LD_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_14 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD---_1LD0LE_1RF1LE_0RA0RD_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD---_1RD0RE_1LF1RE_0LA0LD_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_15 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD---_1LG0LE_1RF1LE_0RA0RD_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD---_1RG0RE_1LF1RE_0LA0LD_1RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_16 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD0LB_1LE0LD_1RF0LE_0RA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD0RB_1RE0RD_1LF0RE_0LA1LE_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_17 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD1LD_0LE1LA_1RF0LG_1LE---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD1RD_0RE1RA_1LF0RG_1RE---_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_18 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD---_0RE0LE_0LF1RF_1LG1LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD---_0LE0RE_0RF1LF_1RG1RA_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_19 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD---_1LA0LE_0LF1LD_0LB1RG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD---_1RA0RE_0RF1RD_0RB1LG_0LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_165_20 : ~halts (TM_from_str "1RB1RE_1RC0RB_0RD0LE_1LE1RF_1LA0LC_1RG---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_0LD0RE_1RE1LF_1RA0RC_1LG---_1LB1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_21 : ~halts (TM_from_str "1RB1RE_1RC0RE_1RD1LA_0LA0LF_1LD1RA_0RD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1LD1RA_0RA0RF_1RD1LA_0LD1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_22 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB---_1LE0LB_1RF0LD_1RA1LG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB---_1RE0RB_1LF0RD_1LA1RG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_23 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD0LG_1RE---_1LF0RG_0RA0LA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD0RG_1LE---_1RF0LG_0LA0RA_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_24 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0LE_0RB0LC_1LF0RG_0LC0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0RE_0LB0RC_1RF0LG_0RC0RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
