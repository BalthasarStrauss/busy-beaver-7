(* CTL7D_1383.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1383) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_00 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD0LA_1LD0LE_1LA1RF_1RG---_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LC_1LD0RA_1RD0RE_1RA1LF_1LG---_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_01 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LE_1RA0RE_1RF1LC_---0RD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1RE_1LA0LE_1LF1RC_---0LD_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_02 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LC_1LE0LD_1RF1RA_---1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RC_1RE0RD_1LF1LA_---1LG_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_03 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RE_1LE1LG_1RF1LE_---0LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD0LE_1RE1RG_1LF1RE_---0RD_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_04 : ~halts (TM_from_str "1RB0LC_1LA0LC_1LD0LD_1RE0LC_0RG0RF_1RE0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RC_1RD0RD_1LE0RC_0LG0LF_1LE0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RB0LA_1LC1RE_0RD1RF_0RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0LB0RA_1RC1LE_0LD1LF_0LG---_1RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_06 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD0LD_1RE0RF_1LG1RA_1RC---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1LD0RD_1LE0LF_1RG1LA_1LC---_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_07 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD---_1LE1LG_0RF1LB_1LG1RG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD---_1RE1RG_0LF1RB_1RG1LG_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_08 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LF_0LG1RE_1RB0RF_1LC1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RF_0RG1LE_1LB0LF_1RC1LE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_09 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LD0LG_1RE1LD_1LF0RD_---1LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RD0RG_1LE1RD_1RF0LD_---1RG_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1383_10 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD1LA_0LE0RF_1LA1LE_1RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD1RA_0RE0LF_1RA1RE_1LG1LB_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB0LF_1RE---_1LA1RC_1LC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB0RF_1LE---_1RA1LC_1RC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB---_0RF0LF_1RG0RA_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB---_0LF0RF_1LG0LA_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LC_0LB0LG_0RF---_1RG0RD_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RC_0RB0RG_0LF---_1LG0LD_0LA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB1RA_0RF1RG_1RD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB1LA_0LF1LG_1LD1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1383_15 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD1RE_1RA0LD_0RF---_1RG0RA_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD1LE_1LA0RD_0LF---_1LG0LA_1LC1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_16 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA1LF_---1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA1RF_---1LG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_17 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LC_0LE1LG_1LA0LC_0RB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RD1RC_0RE1RG_1RA0RC_0LB0LD_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_18 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LD0LD_1RE0LC_0RA0RF_1RG---_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RD0RD_1LE0RC_0LA0LF_1LG---_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_19 : ~halts (TM_from_str "1RB0LC_1LC1RE_---1LD_0RE1LG_0RF1LA_1LE1RB_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_---1RD_0LE1RG_0LF1RA_1RE1LB_1LF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_20 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA0LD_0RC1LF_1RC0RE_1LF1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA0RD_0LC1RF_1LC0LE_1RF1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_21 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LG1LD_1RE0LA_1LA0RF_1LA1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RG1RD_1LE0RA_1RA0LF_1RA1LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1383_22 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD1LB_0RG0RE_1RA1RD_---0LC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD1RB_0LG0LE_1LA1LD_---0RC_0LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_23 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RF1LD_0LE1RD_1LF1RE_0RA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LF1RD_0RE1LD_1RF1LE_0LA0RG_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1383_24 : ~halts (TM_from_str "1RB0LC_1RC0LG_1RD1LE_0LC0RF_1LB1LC_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1LD1RE_0RC0LF_1RB1RC_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
