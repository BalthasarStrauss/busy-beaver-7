(* CTL7D_3332.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3332) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_00 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA0RD_1RC0LE_1LD0LF_1LG1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA0LD_1LC0RE_1RD0RF_1RG1RE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_01 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RF0LD_0RE0LC_0LB0LB_1LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LF0RD_0LE0RC_0RB0RB_1RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_02 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RF0LD_0RE0LC_0LB1RF_1RA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LF0RD_0LE0RC_0RB1LF_1LA0LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LF0LD_1RA0LF_0RC0RG_1RD0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RF0RD_1LA0RF_0LC0LG_1LD0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG0LD_1RA0LC_1RF0RG_1LA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LG0RD_1LA0RC_1LF0LG_1RA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_1RF0RG_1LA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_1LF0LG_1RA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_1RF0RG_1LA0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_1LF0LG_1RA0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF1RG_1LA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF1LG_1RA1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_08 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LG0LD_1RE1LC_1LF1LE_1RA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RG0RD_1LE1RC_1RF1RE_1LA0RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3332_09 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1LB_1LE1LF_0RA---_1LF0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD1RB_1RE1RF_0LA---_1RF0RG_1RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_10 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG0LD_1RE1LC_1LF1LE_1RA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RG0RD_1LE1RC_1RF1RE_1LA0RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_11 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0RB0LC_1LA0LA_1RE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_0LB0RC_1RA0RA_1LE0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_12 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RF0LD_0RE0LC_0LB0LB_1RA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LF0RD_0LE0RC_0RB0RB_1LA0LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_13 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD0LC_1RE1RD_1RB0RF_1RA0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1RD0RC_1LE1LD_1LB0LF_1LA0LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_14 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RE0LD_0RB0LF_1LB1RA_0RG0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LE0RD_0LB0RF_1RB1LA_0LG0RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3332_15 : ~halts (TM_from_str "1RB1RA_1LC1RC_0LE1LD_0LB1RE_1RF0RG_1RA---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_0RE1RD_0RB1LE_1LF0LG_1LA---_1RB0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_16 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LD0RB_1LE1LD_0RA0LF_0LD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RD0LB_1RE1RD_0LA0RF_0RD1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_17 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LG1RD_---0RE_0LF1RG_0RB0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RG1LD_---0LE_0RF1LG_0LB0RE_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_18 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD0LC_1LB0RB_1RG1LF_0LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LD0RC_1RB0LB_1LG1RF_0RB0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_19 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE1LF_1LC1LE_0RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE1RF_1RC1RE_0LF1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_20 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE1RG_1LC1LF_0RA1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE1LG_1RC1RF_0LA1RE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_21 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD0LC_1RE1RG_1LE1RF_1LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_0LD0RC_1LE1LG_1RE1LF_1RC1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_22 : ~halts (TM_from_str "1RB1RA_1RC0LG_1RD---_0RE0RD_1LF1LG_0LB1RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1LD---_0LE0LD_1RF1RG_0RB1LA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3332_23 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LF_1LE0LD_0RA0LC_0LE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RF_1RE0RD_0LA0RC_0RE0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3332_24 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD0LF_0RA0LE_1LD1LE_1LG1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD0RF_0LA0RE_1RD1RE_1RG1RC_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
