(* CTL7D_399.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 399) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_00 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LA_1LC1LG_1RA1RE_---1LD_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1RA_1RC1RG_1LA1LE_---1RD_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_01 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LC_0LE0LG_1LE1RA_1RD0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1RC_0RE0RG_1RE1LA_1LD0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_02 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD0LD_1LE0RG_1RA0LF_0LD1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1LD0RD_1RE0LG_1LA0RF_0RD1RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_03 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD1LE_1LE1RG_1LC0RA_0LE---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1LD1RE_1RE1LG_1RC0LA_0RE---_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_04 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD---_1LE0RG_1RD1LF_1LA1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD---_1RE0LG_1LD1RF_1RA1RE_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_05 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD---_1RE1LF_0LF0RG_1LA1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD---_1LE1RF_0RF0LG_1RA1RD_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_06 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD---_1RE1LF_1RF0RG_1LA1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD---_1LE1RF_1LF0LG_1RA1RD_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_07 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD0LF_1LE1RD_1LA0LC_0LG0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD0RF_1RE1LD_1RA0RC_0RG0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_08 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD0RB_1LD1RE_---0RA_1LG1LF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD0LB_1RD1LE_---0LA_1RG1RF_0RA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_09 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LC0LD_1LE1LD_1RA0LE_---1RG_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RC0RD_1RE1RD_1LA0RE_---1LG_0RG1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_10 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RA_0LE1LE_0LA1LE_1RD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0LA_0RE1RE_0RA1RE_1LD0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_11 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RA_1RE1LD_---1RC_1RD0LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1LA_1LE1RD_---1LC_1LD0RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_12 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RD_0LE0RG_---0RF_1LG0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1LD_0RE0LG_---0LF_1RG0RC_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_13 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RD_1RE1LA_1LD---_1LA0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD0LD_1LE1RA_1RD---_1RA0RA_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_14 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RD_1RE1LA_1LD---_1RC0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD0LD_1LE1RA_1RD---_1LC0RA_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_15 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RD_0RE0RG_1LF---_1LA0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1LD_0LE0LG_1RF---_1RA0RA_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_16 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0RF_1LD1RE_---1RF_0LG1LF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0LF_1RD1LE_---1LF_0RG1RF_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_17 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RA_1LE0LF_1RD0LA_1LA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LA_1RE0RF_1LD0RA_1RA0RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_18 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RE_1RE---_1LA0RA_1LE0LB_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LE_1LE---_1RA0LA_1RE0RB_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_399_19 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_1LE1RE_0RA0LB_1LA1RD_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_1RE1LE_0LA0RB_1RA1LD_1LD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_20 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0LA_1LE0LE_1RF1LC_1LA1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD0RA_1RE0RE_1LF1RC_1RA1LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_21 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0LC_0LE0LA_1RA1LF_0LD0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD0RC_0RE0RA_1LA1RF_0RD0LC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_22 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LF_0LE1LA_1RC1RB_0LC---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RF_0RE1RA_1LC1LB_0RC---_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LA_1RE1RA_1LC0LB_1LA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RA_1LE1LA_1RC0RB_1RA0RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_399_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LD_1RE1LA_1LD0LB_1RD0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RD_1LE1RA_1RD0RB_1LD0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
