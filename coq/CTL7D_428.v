(* CTL7D_428.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 428) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_00 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0LE_1RB0LD_---1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0RE_1LB0RD_---1LG_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_01 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD1LA_1RE1RD_1RF1LG_1LA---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1LD1RA_1LE1LD_1LF1RG_1RA---_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_02 : ~halts (TM_from_str "1RB0LA_0RC0RD_0RD0LG_1LE0RA_0LF---_1LG0LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0LD0RG_1RE0LA_0RF---_1RG0RE_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_03 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LA0RE_1RE1LC_1RF0RG_1LA0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RA0LE_1LE1RC_1LF0LG_1RA0RG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_428_04 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD0RE_1LA0RB_1RF0LE_1RD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD0LE_1RA0LB_1LF0RE_1LD0LG_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_05 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_06 : ~halts (TM_from_str "1RB0LA_0RC1LF_1RD0LE_1RE0RE_1LC0RA_1LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1LD0RE_1LE0LE_1RC0LA_1RD1RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_07 : ~halts (TM_from_str "1RB0LA_0RC1RC_1RD1RF_1LE1RB_1LA1LE_0RG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1LD1LF_1RE1LB_1RA1RE_0LG0RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_428_08 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA0LF_0RE1RC_0LC0RB_1RG1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA0RF_0LE1LC_0RC0LB_1LG1LF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_09 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RA_1LE0LC_1RF1LD_0RC0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LA_1RE0RC_1LF1RD_0LC0LG_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RA_1LE0RC_1LA0LD_---1LG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LA_1RE0LC_1RA0RD_---1RG_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RA_1LE0RC_1LA0LD_---1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LA_1RE0LC_1RA0RD_---1LG_1RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_12 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RA_1LE0RC_1LA0LD_---1RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LA_1RE0LC_1RA0RD_---1LG_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_13 : ~halts (TM_from_str "1RB0LA_1LB0LC_0RD1LC_0LE1RF_1LA---_1RG0LB_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0LD1RC_0RE1LF_1RA---_1LG0RB_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_428_14 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LG0LD_1RE---_1RF1RC_0RF0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RG0RD_1LE---_1LF1LC_0LF0LB_0RG1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_428_15 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_---0RE_0RF1RC_1LF1RA_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_---0LE_0LF1LC_1RF1LA_0RD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_16 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LC_1LA0RA_1RC1RF_0RG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RC_1RA0LA_1LC1LF_0LG1RD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_17 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0RB0LF_0RD1LE_1RD1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0LB0RF_0LD1RE_1LD1RG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_428_18 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RB1LD_1LC0LE_1RC1RF_1RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LB1RD_1RC0RE_1LC1LF_1LA0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_19 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RE1LD_0RB0LF_1LC1RA_1RG1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LE1RD_0LB0RF_1RC1LA_1LG1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_20 : ~halts (TM_from_str "1RB0LA_1LC0RF_---1LD_0LE0LA_0RF0LB_1RB1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_---1RD_0RE0RA_0LF0RB_1LB1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_21 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LD1RC_1LF0LE_---1LC_0RB1LA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1RD1LC_1RF0RE_---1RC_0LB1RA_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_428_22 : ~halts (TM_from_str "1RB0LA_1LC1LA_1RD0LB_---0RE_0RF1RC_1RG1RE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_1LD0RB_---0LE_0LF1LC_1LG1LE_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_23 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RF1LD_0LE1LA_1RC---_1RA1RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_0LF1RD_0RE1RA_1LC---_1LA1LG_0LF1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_428_24 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LA1RD_0RC1LE_---0LF_1RD0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RA1LD_0LC1RE_---0RF_1LD0RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
