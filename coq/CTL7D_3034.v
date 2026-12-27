(* CTL7D_3034.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3034) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_00 : ~halts (TM_from_str "1RB0LC_1LC---_0LA0LD_1LE1LC_1RF0RG_0RB1RE_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0RA0RD_1RE1RC_1LF0LG_0LB1LE_0LD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_01 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RE0LD_1LB---_0RA1LF_0RC1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LE0RD_1RB---_0LA1RF_0LC1RA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3034_02 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LB_0RG0RE_1RA1RD_---1LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LD1RB_0LG0LE_1LA1LD_---1RE_0LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LA1LD_1RE0LF_1RD0RF_1LG0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RA1RD_1LE0RF_1LD0LF_1RG0LB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LG0LD_0LE0LF_1LA1RE_1RF0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RG0RD_0RE0RF_1RA1LE_1LF0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3034_05 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RF1LA_0RG0RE_1LF1RB_1LC1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LF1RA_0LG0LE_1RF1LB_1RC1RE_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1RB1LC_1RG0RF_1LC1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1LB1RC_1LG0LF_1RC1LD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0LB_1RE0LA_0RG0RF_1RD0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0RB_1LE0RA_0LG0LF_1LD0LC_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3034_08 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RF1LD_1RE1LA_1RA1RF_0RG0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LF1RD_1LE1RA_1LA1LF_0LG0LD_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_09 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LC1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RC1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_10 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LG_1RE0LD_1RE0RF_1LC1RF_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1RG_1LE0RD_1LE0LF_1RC1LF_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_11 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD0RE_0LA1LC_1RG0RF_0RB1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1RD0LE_0RA1RC_1LG0LF_0LB1LE_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_12 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RE_1LF1LE_0LG0RA_1LA1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1RD0LE_1RF1RE_0RG0LA_1RA1LA_0LD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_1RE1RA_---1LF_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_1LE1LA_---1RF_0RG0RF_1LG0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3034_14 : ~halts (TM_from_str "1RB0LC_1RC0RB_1RD0RE_1LE1LF_1RD0LD_1LG1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1LD0LE_1RE1RF_1LD0RD_1RG1LG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_15 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA1LD_1LE1LG_1LC0LD_1RB1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RA1RD_1RE1RG_1RC0RD_1LB1LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_16 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD0LE_1LB---_1LA1LE_0RA0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0LD0RE_1RB---_1RA1RE_0LA0LG_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_17 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1LA_---0LE_1RB0RF_0LB1RA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1RA_---0RE_1LB0LF_0RB1LA_0LF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_18 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RE_1RE1RC_0LF1LE_0RG0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LE_1LE1LC_0RF1RE_0LG0RG_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_19 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RE_1LB1LD_---0RF_---1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LE_1RB1RD_---0LF_---1LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_20 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD---_1LA0LA_1RF1RE_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD---_1RA0RA_1LF1LE_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_21 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LF_0LA1LE_0LB1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1RF_0RA1RE_0RB1RG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_22 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0LB_1RE1LG_1LF1LB_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0RB_1LE1RG_1RF1RB_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_23 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RA_1LE0LG_0LA1LF_1LD0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LA_1RE0RG_0RA1RF_1RD0RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3034_24 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD0RF_1RE0LA_1LD1RG_1RA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1LD0LF_1LE0RA_1RD1LG_1LA0RD_0LF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
