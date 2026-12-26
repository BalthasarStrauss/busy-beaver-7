(* CTL7D_1448.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1448) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_00 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RE0RD_1RC---_1LA1RG_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0LE0LD_1LC---_1RA1LG_1LG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_01 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RG0RD_1RE0RG_0LF---_0LD1LA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LG0LD_1LE0LG_0RF---_0RD1RA_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_02 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RD1LA_0RE1RB_1LE0RA_1LB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1LD1RA_0LE1LB_1RE0LA_1RB1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_03 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RA1LD_1LA0LG_0RB1RC_1LA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_0LA1RD_1RA0RG_0LB1LC_1RA0RD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RF0LD_1LA1LD_1RB1RA_1LD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_0LF0RD_1RA1RD_1LB1LA_1RD0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_05 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LE_1RC1LE_0LF0RF_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0RE_1LC1RE_0RF0LF_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_06 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LD_0RE1LA_1LF0RG_1RG0LD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RD_0LE1RA_1RF0LG_1LG0RD_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_07 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD1RE_0LE---_1RB1LA_1LG1LD_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD1LE_0RE---_1LB1RA_1RG1RD_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_08 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD1RF_1LE1RA_1RF1LE_1RD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD1LF_1RE1LA_1LF1RE_1LD1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_09 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD1LA_1LC1LE_1LA0LD_1LA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD1RA_1RC1RE_1RA0RD_1RA1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RE_0LE1LB_1RG0RF_1LC0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LE_0RE1RB_1LG0LF_1RC0RD_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RD_1RE---_0LA0RA_1LA1LF_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LD_1LE---_0RA0LA_1RA1RF_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_12 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_1LE1RA_1LD0LF_1LA0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_1RE1LA_1RD0RF_1RA0RA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_13 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD1RG_1RE1RG_1LA---_0LA0LD_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD1LG_1LE1LG_1RA---_0RA0RD_1RF0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_14 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD1LC_1LA0LA_1LG1LA_1LC0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD1RC_1RA0RA_1RG1RA_1RC0RE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_15 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LB0LD_0RE0RC_1RF1LE_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RB0RD_0LE0LC_1LF1RE_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_16 : ~halts (TM_from_str "1RB0LF_0RC1LG_0LD0RB_1RE---_1LA---_0RE1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0RD0LB_1LE---_1RA---_0LE1RC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1448_17 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LE0LD_1LC1LE_0RA1RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RE0RD_1RC1RE_0LA1LF_1LE1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1448_18 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RA0LD_0LE0LG_1LA1LB_0RD0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LA0RD_0RE0RG_1RA1RB_0LD0LC_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_19 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1RC_0RE0LG_1RF---_1LA0RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD1LC_0LE0RG_1LF---_1RA0LF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_20 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RG1LD_0LE---_1LF0RB_1LA1LB_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LG1RD_0RE---_1RF0LB_1RA1RB_1LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_21 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE0RG_1RA---_0LD0LA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE0LG_1LA---_0RD0RA_0RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_22 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1RG_1RA---_0LD0LA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE1LG_1LA---_0RD0RA_1RC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_23 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LB_0RB1RE_1LA1RA_---1LG_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RB_0LB1LE_1RA1LA_---1RG_1LE1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1448_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1RB_0RB1LA_1LA---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1LB_0LB1RA_1RA---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
