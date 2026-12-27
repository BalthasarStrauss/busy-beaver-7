(* CTL7D_5239.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5239) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_0LA0LE_0LA1LD_0LB---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LF_0RA0RE_0RA1RD_0RB---_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_01 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LD0LC_1LE0LE_1RB1LD_---0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_1RD0RC_1RE0RE_1LB1RD_---0LG_1LD1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD1RF_1LE0LG_0LA0LB_1LA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD1LF_1RE0RG_0RA0RB_1RA1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LA0RD_0LB1LA_1LD0RF_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_0RA0LD_0RB1RA_1RD0LF_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_04 : ~halts (TM_from_str "1RB1LA_1LC1LF_0RB1RD_---0RE_0RF1RC_1LG0LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_0LB1LD_---0LE_0LF1LC_1RG0RG_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5239_05 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LB0RF_0LE0LB_0LC0RG_0RE---_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RB0LF_0RE0RB_0RC0LG_0LE---_0LA1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_06 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LE1RA_1RC1LD_---0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LF_1RE1LA_1LC1RD_---0LG_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RF_0RE0LA_1LC0LB_0RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1LD0LF_0LE0RA_1RC0RB_0LG0LB_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RF_1RE0LA_0LA1RD_0RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1LD0LF_1LE0RA_0RA1LD_0LG0LB_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_09 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0LB_1LC0RG_1RA0RF_0LB1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0RB_1RC0LG_1LA0LF_0RB1RD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_10 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE0RD_0LB1RA_1RF0RC_1LD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LE0LD_0RB1LA_1LF0LC_1RD1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_11 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RG1LD_0LE0RC_0RF0LA_0LC---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_1LG1RD_0RE0LC_0LF0RA_0RC---_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_12 : ~halts (TM_from_str "1RB1LB_0RC0LB_1RD1LF_1RE---_1LF0RA_1RE1LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RB_1LD1RF_1LE---_1RF0LA_1LE1RG_1RB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_13 : ~halts (TM_from_str "1RB1LB_1LC0LD_1LF1LA_1RA0RE_0RD0LB_0LE0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1RF1RA_1LA0LE_0LD0RB_0RE0RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_14 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RD1LD_0RA0LE_0LG1LA_0LF1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1LD1RD_0LA0RE_0RG1RA_0RF1LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_15 : ~halts (TM_from_str "1RB1LB_1LC1RD_---0LD_1LE0RA_1LF0LF_1LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_---0RD_1RE0LA_1RF0RF_1RA0RG_0LE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_16 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_0RC0RF_1RG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_0LC0LF_1LG0RD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_17 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD1LB_---0RE_1RF0RF_1LA0LG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LA_1LD1RB_---0LE_1LF0LF_1RA0RG_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_18 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD1LB_---0RE_1RF1RG_1LD0LA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LA_1LD1RB_---0LE_1LF1LG_1RD0RA_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_19 : ~halts (TM_from_str "1RB1LC_0LC0LF_1RD0LC_1RE0RC_1LB0RG_0LC1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RF_1LD0RC_1LE0LC_1RB0LG_0RC1RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_20 : ~halts (TM_from_str "1RB1LC_0LC1LF_1RD0LC_1RE0RC_1LF0RG_0LC0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RF_1LD0RC_1LE0LC_1RF0LG_0RC0RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_21 : ~halts (TM_from_str "1RB1LC_0RC0LE_0LD0RG_1LE---_0LA1LF_1LB0RB_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RE_0RD0LG_1RE---_0RA1RF_1RB0LB_1LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5239_22 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD1RG_0LA1RE_1LF0RA_---0LD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1LD1LG_0RA1LE_1RF0LA_---0RD_0RD0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5239_23 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LA_1RE0RA_---1RF_1LA1RG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RA_1LE0LA_---1LF_1RA1LG_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5239_24 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_0LE1LD_1LA1LG_0LG0RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD---_0RE1RD_1RA1RG_0RG0LG_0LA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
