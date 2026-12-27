(* CTL7D_6056.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6056) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_00 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD0RA_0LE0LD_1LG1LA_1LB0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD0LA_0RE0RD_1RG1RA_1RB0LE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_01 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RF_0RA0LE_0LE0LD_1RB---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LF_0LA0RE_0RE0RD_1LB---_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_02 : ~halts (TM_from_str "1RB1RC_0RC1LE_1RD1RA_1LB---_1LE0LF_0LD0LG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1LD1LA_1RB---_1RE0RF_0RD0RG_1LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_03 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD0RA_1LE0LD_---0LF_1RG1LB_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RG_1RD0LA_1RE0RD_---0RF_1LG1RB_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_04 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD1RG_1LE---_1LF1LF_1LG0LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD1LG_1RE---_1RF1RF_1RG0RG_0LA0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_05 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RC_1RA0LE_0RA1LF_1LD0LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LC_1LA0RE_0LA1RF_1RD0RG_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_06 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RD1LB_---0RE_1LF1RE_0RG0LG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_0LD1RB_---0LE_1RF1LE_0LG0RG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LG1LD_1LE0LF_0RB0LB_1LE---_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RG1RD_1RE0RF_0LB0RB_1RE---_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_08 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0RD_0LG0LE_1LF0RG_1RC0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0LD_0RG0RE_1RF0LG_1LC0RD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_09 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1LF_1LG1LE_0LE1RA_0RB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1RF_1RG1RE_0RE1LA_0LB0LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_10 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RA1LC_1LE0RD_1LG1LF_1RD---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LA1RC_1RE0LD_1RG1RF_1LD---_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6056_11 : ~halts (TM_from_str "1RB1RD_0LC1LF_0RC1LD_1RA1RE_0LA1RF_1LG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RF_0LC1RD_1LA1LE_0RA1LF_1RG0LE_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6056_12 : ~halts (TM_from_str "1RB1RD_0LC1RC_0RG1LD_1RA0LE_0LB0LF_0LD0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_0LG1RD_1LA0RE_0RB0RF_0RD0LE_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_13 : ~halts (TM_from_str "1RB1RD_0RC1LB_1RD0LB_0RE1RC_1LE0LF_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_1LD0RB_0LE1LC_1RE0RF_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_14 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_0RE0RD_0RB0RF_1LF1LG_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_0LE0LD_0LB0LF_1RF1RG_0RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_15 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1RE0RG_1LF0RD_1LE0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1LE0LG_1RF0LD_1RE0LG_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_16 : ~halts (TM_from_str "1RB1RD_1LC---_0LG0RA_1LE1RA_0RC0LF_0LE0LD_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RG0LA_1RE1LA_0LC0RF_0RE0RD_1LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_17 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LC1RB_0RE0RB_1RF0LG_1LA---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RC1LB_0LE0LB_1LF0RG_1RA---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_18 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA1LA_---1RE_0RG1RF_1RC0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA1RA_---1LE_0LG1LF_1LC0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_19 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_0RE0LB_0RB0RE_1LG1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_0LE0RB_0LB0LE_1RG1RE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_20 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RB0LC_1LE1LF_0LF1LE_1RC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LB0RC_1RE1RF_0RF1RE_1LC0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_21 : ~halts (TM_from_str "1RB1RD_1LC1RF_---0LD_1RE1RB_1RA0RB_1RA0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_---0RD_1LE1LB_1LA0LB_1LA0RG_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_22 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RC0LE_0RE1LB_0RF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LA_1LC0RE_0LE1RB_0LF1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_23 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD---_1LE0RD_1LG0LB_0RC1LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1LD---_1RE0LD_1RG0RB_0LC1RC_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6056_24 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD---_1LE0RD_1RA0LB_1LG0LE_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_1RD---_1RE0LD_1LA0RB_1RG0RE_1RC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
