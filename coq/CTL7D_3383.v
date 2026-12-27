(* CTL7D_3383.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3383) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LC_1LF1LE_0LC1LF_1LA0LD_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RC_1RF1RE_0RC1RF_1RA0RD_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_01 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RG_1LE0LE_1RF0LD_0RA0RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LG_1RE0RE_1LF0RD_0LA0LD_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_02 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA0RD_0RB1RF_0RF---_1RG0LC_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LE_1RA0LD_0LB1LF_0LF---_1LG0RC_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_03 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0LD_1RE1LD_0RF1LC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0RD_1LE1RD_0LF1RC_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3383_04 : ~halts (TM_from_str "1RB0LA_0RC0RD_0LC1LA_1RE0RD_1RF1RE_1LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0RC1RA_1LE0LD_1LF1LE_1RA0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3383_05 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_1RD0LC_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LE_1RA0LB_1LD0RC_0LE1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_06 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD---_0LE1RA_0RB1LE_1RG1LD_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD---_0RE1LA_0LB1RE_1LG1RD_1RG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3383_07 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_1RC---_0RE0RF_1LG0LC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_1LC---_0LE0LF_1RG0RC_0RG1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RF0LD_1RA1LG_0RC---_0RD0LD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LF0RD_1LA1RG_0LC---_0LD0RD_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_09 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD0LC_1LE1LG_1RB0RF_1RA---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD0RC_1RE1RG_1LB0LF_1LA---_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_10 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_11 : ~halts (TM_from_str "1RB0LA_1RC0LC_1RD0LB_0RE---_0RF0RA_1LF0RG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_1LD0RB_0LE---_0LF0LA_1RF0LG_1RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3383_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_0RG0LE_0RF1LE_1LA0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_0LG0RE_0LF1RE_1RA0RB_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3383_13 : ~halts (TM_from_str "1RB0LA_1RC0RD_1RD0LF_1LE0RF_1RF1LE_0RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1LD0RF_1RE0LF_1LF1RE_0LG0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3383_14 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD0RC_0RE1RF_1LF1RG_1LE0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD0LC_0LE1LF_1RF1LG_1RE0RA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_15 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RB_1LE0LD_1RF0LE_1RF0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LB_1RE0RD_1LF0RE_1LF0LB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_16 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RA1LD_1LE1LA_0LC0RC_1RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LA1RD_1RE1RA_0RC0LC_1LG1LC_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_17 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LF1LD_0LE---_0LF0LE_1LA1LD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RF1RD_0RE---_0RF0RE_1RA1RD_0LB0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_18 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD0LF_1LE---_1RA1RF_1LC1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD0RF_1RE---_1LA1LF_1RC1RG_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_19 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD1RE_0LA1LD_1RC0RF_1RB1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD1LE_0RA1RD_1LC0LF_1LB1LG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_20 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE1RB_1LA0LF_1RC1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE1LB_1RA0RF_1LC1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3383_21 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0LA_1LE0RF_0LA0LD_0LC0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0RA_1RE0LF_0RA0RD_0RC0LB_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_22 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LB0RD_1RC1RE_1RF0RG_0RB0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RB0LD_1LC1LE_1LF0LG_0LB0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_23 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1RE1LB_1RA0RG_0LF1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF0RD_1LE1RB_1LA0LG_0RF1RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3383_24 : ~halts (TM_from_str "1RB0LB_1LC1LA_0LD0RA_1RE0LB_0RF---_1RG1RE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0RD0LA_1LE0RB_0LF---_1LG1LE_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
