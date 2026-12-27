(* CTL7D_5542.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5542) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LB0LD_1LA0RC_0RC1RE_0LA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RB0RD_1RA0LC_0LC1LE_0RA1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA---_0RB1LA_1LG0LE_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA---_0LB1RA_1RG0RE_1LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RB1LA_1LG0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RA---_0LB1RA_1RG0RE_1LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RE0LD_1LA1LG_1RB1RA_0LC1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LE0RD_1RA1RG_1LB1LA_0RC1RB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RA_0RD0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LA_0LD0RG_0RC0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RF_0RB0LG_0LC0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LF_0LB0RG_0RC0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LE_0RF0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RE_0LF0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_07 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LB0RD_---1RE_1LA1RF_0RG0LB_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1RB0LD_---1LE_1RA1LF_0LG0RB_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_08 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0RB0LG_1LB0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RD_0LB1RE_0LB0RG_1RB0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_09 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1LD_0LB0RD_1LA1RC_---1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE1RD_0RB0LD_1RA1LC_---1RG_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_10 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF1LD_1LA1LE_1LG0LC_0RA0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LF1RD_1RA1RE_1RG0RC_0LA0LE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_11 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RE1LD_1RE1LG_1RB0LA_0RC1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LE1RD_1LE1RG_1LB0RA_0LC1RC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5542_12 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE0LD_1RA0LC_0RF0LB_1LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE0RD_1LA0RC_0LF0RB_1RD0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5542_13 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE0LD_0RB1RB_1LF1LA_0RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1LE0RD_0LB1LB_1RF1RA_0LG1RE_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1RA1LA_1RB1RG_0RC0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1LA1RA_1LB1LG_0LC0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_15 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_1LE---_1LA1LD_1LG1LG_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_0LA0RD_1RE---_1RA1RD_1RG1RG_0RC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_16 : ~halts (TM_from_str "1RB0LF_1LC1RG_---1LD_0RE0LA_1LE1LF_0RG0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_---1RD_0LE0RA_1RE1RF_0LG0RC_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_17 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RE_1LE0RA_1RC0RF_---0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD1LE_1RE0LA_1LC0LF_---0RG_1RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_18 : ~halts (TM_from_str "1RB0LF_1RC0LE_0LD1RA_1LA1RE_0RC1LF_0RG1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0RD1LA_1RA1LE_0LC1RF_0LG1RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_19 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RB_---0LE_1LG1LA_1LE0LD_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LB_---0RE_1RG1RA_1RE0RD_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5542_20 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB0LB_1RG0LE_1LF1RF_1RE0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RB0RB_1LG0RE_1RF1LF_1LE0RA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_0RF1LE_0LG1LC_0RA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LB_0LF1RE_0RG1RC_0LA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_22 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RE_1RB0LC_0RA0RG_0RB1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1LE_1LB0RC_0LA0LG_0LB1RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_23 : ~halts (TM_from_str "1RB0LG_0LC0LD_1RE1LA_1LC1LB_0RE0RF_1LD1RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RD_1LE1RA_1RC1RB_0LE0LF_1RD1LF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5542_24 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_1LE1RD_0LA1LF_0RA0LE_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RC_1RE1LD_0RA1RF_0LA0RE_0LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
