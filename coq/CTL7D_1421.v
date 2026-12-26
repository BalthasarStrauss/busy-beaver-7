(* CTL7D_1421.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1421) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_00 : ~halts (TM_from_str "1RB1RB_1RC0RE_0RD0RA_1LA1RG_1LE0LF_1LB1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_0LD0LA_1RA1LG_1RE0RF_1RB1RA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_01 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG0LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG0RG_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_02 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG0RG_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_03 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1RG_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_04 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1LG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1RG_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_05 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1RB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1LB_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_06 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1RB_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1LB_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_07 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1LB_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_08 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0LC_0RB0RB_1LF1RE_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD0RC_0LB0LB_1RF1LE_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1421_09 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_---1LB_1LG0LF_1LE1LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD0LA_---1RB_1RG0RF_1RE1RC_0LA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1421_10 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_---1LB_1LG0LF_1LE1LC_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD0LA_---1RB_1RG0RF_1RE1RC_1LF0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1421_11 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD1RG_0RA0LE_0LA0LF_1LA1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD1LG_0LA0RE_0RA0RF_1RA1RE_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_12 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD1RC_1LE1RG_1RB0LF_1LE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1LD1LC_1RE1LG_1LB0RF_1RE0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_13 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD1LA_0LF1LE_0LE1LC_0RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_0RD1RA_0RF1RE_0RE1RC_0LA0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_14 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1LE_1LA0LA_0LC1LC_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1RE_1RA0RA_0RC1RC_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_15 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1LE_1LA1RC_0LC1LC_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1RE_1RA1LC_0RC1RC_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_16 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RA_1LE0LD_0LF1LG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1LA_1RE0RD_0RF1RG_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_17 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD0LC_0RE0RG_1LF1RA_0LF1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1LD0RC_0LE0LG_1RF1LA_0RF1RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_18 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD1RE_0LE1LD_0RG1LF_1RA0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1LD1LE_0RE1RD_0LG1RF_1LA0RF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_19 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD1RE_0LE1LD_0RG1LF_1RA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1LD1LE_0RE1RD_0LG1RF_1LA0RF_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_20 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD1RE_0LE1LD_1RG1LF_1RA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1LD1LE_0RE1RD_1LG1RF_1LA0RF_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_21 : ~halts (TM_from_str "1RB1RB_1RC0RF_1RD1RE_0LE1LD_1RG1LF_1RA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1LD1LE_0RE1RD_1LG1RF_1LA0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1421_22 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD0RA_1RE0LE_1LD0LF_1LC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_0LD0LA_1LE0RE_1RD0RF_1RC0LA_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1421_23 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD0RA_1RE0LE_1LD0LF_1LC1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_0LD0LA_1LE0RE_1RD0RF_1RC1LF_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1421_24 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1LE_0RF0LC_0LB0RE_0RA1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1RE_0LF0RC_0RB0LE_0LA1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
