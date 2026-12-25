(* CTL7D_446.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 446) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_00 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0LC_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RD0RC_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_01 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0RC_1LE1LF_1RD0LA_1RA1RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RD0LC_1RE1RF_1LD0RA_1LA1LG_0LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_02 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LC_1LE0RC_0RG1LF_1LG0LA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LD1RC_1RE0LC_0LG1RF_1RG0RA_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_03 : ~halts (TM_from_str "1RB0LE_0LC0LB_0RE1LD_1RA1LF_1RD0RD_0LG1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RB_0LE1RD_1LA1RF_1LD0LD_0RG1RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_04 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RG1RD_1LE0RA_0LF1LF_1LA1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LG1LD_1RE0LA_0RF1RF_1RA1RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_05 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RE0LD_1LC1LD_0RF0RA_1RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1LE0RD_1RC1RD_0LF0LA_1LG1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_06 : ~halts (TM_from_str "1RB0LE_0LC0RD_---1LA_1RE0LB_1RF1LA_1LE0RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_---1RA_1LE0RB_1LF1RA_1RE0LG_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1LE1LB_1LA0LG_0RG1LF_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_---1RD_1RE1RB_1RA0RG_0LG1RF_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1LC_0RA0LC_1LA1RD_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1RC_0LA0RC_1RA1LD_1LA0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0LB_1LE1LB_1LD1LC_---1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LD0RB_1RE1RB_1RD1RC_---1LG_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_10 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LF1RD_0RE---_1LF1LC_1LA0RC_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_0RF1LD_0LE---_1RF1RC_1RA0LC_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_11 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LD1LC_1RA---_1LE1LF_0LD0LC_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1RD1RC_1LA---_1RE1RF_0RD0RC_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_12 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LE1RD_1RE1RF_1LA1LD_---0RC_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1RE1LD_1LE1LF_1RA1RD_---0LC_1LB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_13 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1LD_1LC0LF_---1RA_1RG1LG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1LE1RD_1RC0RF_---1LA_1LG1RG_1LB0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_14 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LE1RD_0RB0RF_0RC1LF_1LA1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_1RE1LD_0LB0LF_0LC1RF_1RA1LG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_15 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RE0RD_0RB0RF_1LA0LC_1LG0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LE0LD_0LB0LF_1RA0RC_1RG0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_16 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RF_1LA0RF_1LF1LG_0LA1LF_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0RD0LF_1RA0LF_1RF1RG_0RA1RF_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_17 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_0RE0RB_1LF1LG_0LA0RA_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_0LE0LB_1RF1RG_0RA0LA_0RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_18 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RB_0RE0RB_1LF1LG_0LA0RA_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LB_0LE0LB_1RF1RG_0RA0LA_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_19 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD0RF_1LE1RD_---1LF_0LG1LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD0LF_1RE1LD_---1RF_0RG1RG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_20 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD1RF_1LE0RG_1RF1LA_1RD---_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD1LF_1RE0LG_1LF1RA_1LD---_0RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_21 : ~halts (TM_from_str "1RB0LE_0RC0LC_0RD1LC_1LE0LA_1LF0LG_1LA1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0LD1RC_1RE0RA_1RF0RG_1RA1RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_446_22 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RF_0LE1LE_1RF0LD_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD1LF_0RE1RE_1LF0RD_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_446_23 : ~halts (TM_from_str "1RB0LE_0RC0LD_0LD1RD_1RE0RG_1LA1RF_0LA---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_0RD1LD_1LE0LG_1RA1LF_0RA---_1LG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_446_24 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0LA_1LB0RD_1LF0LC_0LG0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1LD0RA_1RB0LD_1RF0RC_0RG0RC_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
