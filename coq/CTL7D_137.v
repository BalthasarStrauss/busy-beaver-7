(* CTL7D_137.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 137) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LG_1RE1LE_1LF1RC_1RG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RG_1LE1RE_1RF1LC_1LG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0LA_0LA1LE_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0RA_0RA1RE_0RF0LG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_02 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RE_0LA0RG_0LA0LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LE_0RA0LG_0RA0RF_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RE_0LA1RG_0LA0LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LE_0RA1LG_0RA0RF_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LE0LE_0LA1LE_0LF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RE0RE_0RA1RE_0RF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_05 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LE1LF_0LA1LE_0LF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RE1RF_0RA1RE_0RF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1RE0LA_0LA1LD_0LF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1LE0RA_0RA1RD_0RF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_07 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_1LE0RF_0RG1LF_0LE0RA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_1RE0LF_0LG1RF_0RE0LA_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RG_1LA1LD_1LF0LA_0LG0LF_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LG_1RA1RD_1RF0RA_0RG0RF_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_137_09 : ~halts (TM_from_str "1RB1LE_0RC0LB_1RD0RF_0LA0RA_1LD1LA_0RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1LD0LF_0RA0LA_1RD1RA_0LG1LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_10 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RF_0LA---_1LB1LA_1RG0RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1LF_0RA---_1RB1RA_1LG0LG_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD1RA_1LE1RB_0LF---_1LG0LA_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_0LD1LA_1RE1LB_0RF---_1RG0RA_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RE_0LA0RA_1RF1RB_---1LG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LE_0RA0LA_1LF1LB_---1RG_1LD1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RG_0LA1LF_0LF---_1LG0LB_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LG_0RA1RF_0RF---_1RG0RB_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_14 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RA_0LA0LG_0LF1LE_1LD1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0LA_0RA0RG_0RF1RE_1RD1RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_15 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RA_0LA0LG_0LF1LE_1LD1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0LA_0RA0RG_0RF1RE_1RD1RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_16 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RF_0LE1LD_0LF0LC_0RA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0LF_0RE1RD_0RF0RC_0LA0RG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_17 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0LA_1LA1RF_1LF1LE_1RG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0RA_1RA1LF_1RF1RE_1LG0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_18 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RA_0LE---_0LF1LC_1LG0RG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0LA_0RE---_0RF1RC_1RG0LG_0RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_19 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RA_0LE---_0LF1LC_1LG1RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0LA_0RE---_0RF1RC_1RG1LB_0RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_20 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD---_1LA1RG_1LF0LE_0RF0LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD---_1RA1LG_1RF0RE_0LF0RD_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_21 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA1RF_1LF1RG_0RG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA1LF_1RF1LG_0LG0RA_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_137_22 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RG_1RA0LC_0RF0LD_0LC0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LG_1LA0RC_0LF0RD_0RC0LB_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_23 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD---_0LA0RE_1LA0LG_1RD1RF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD---_0RA0LE_1RA0RG_1LD1LF_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_137_24 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LA_0LE1LA_0LG1LA_1RC1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0RA_0RE1RA_0RG1RA_1LC1LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
