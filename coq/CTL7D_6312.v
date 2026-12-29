(* CTL7D_6312.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6312) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_00 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RA_1LE0LF_0RC0LF_1LG1LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD0LA_1RE0RF_0LC0RF_1RG1RA_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_01 : ~halts (TM_from_str "1RB---_0RC1LE_0LD0RA_1LB0LF_0RD1RC_1LG0LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0RD0LA_1RB0RF_0LD1LC_1RG0RC_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_02 : ~halts (TM_from_str "1RB---_1LC1LG_0LA0RD_1LF1RE_1RD0RE_1LB0LF_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RA0LD_1RF1LE_1LD0LE_1RB0RF_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_03 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RB_1LF0RE_0RC1RB_0LG0RC_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0RD0LB_1RF0LE_0LC1LB_0RG0LC_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_04 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LE_1RE0RG_1LE1LB_0LA0RA_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RE_1LE0LG_1RE1RB_0RA0LA_0LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LC1LD_1LE1RE_0LF0RB_0LG0LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RC1RD_1RE1LE_0RF0LB_0RG0RA_1RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_06 : ~halts (TM_from_str "1RB0LA_1RC0RD_1RD0LG_1LE0RA_---0LF_1RF1RD_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1LD0RG_1RE0LA_---0RF_1LF1LD_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_07 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RE0LD_1LA1LG_1RF---_1LC0RB_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0LE0RD_1RA1RG_1LF---_1RC0LB_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_08 : ~halts (TM_from_str "1RB0LB_0RC1LA_0RD0LA_1LE1RF_0LC---_1LB1RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_0LD0RA_1RE1LF_0RC---_1RB1LG_0LE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_09 : ~halts (TM_from_str "1RB0LB_0RC1LC_0RD0LB_0RE1RG_1LF0LA_0LE---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_0LD0RB_0LE1LG_1RF0RA_0RE---_1RB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_10 : ~halts (TM_from_str "1RB0LB_1RC1LA_0LD0RD_1RE1LD_---1RF_0RC1RG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_0RD0LD_1LE1RD_---1LF_0LC1LG_1RG1RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LE1LG_0RB0LF_1LA---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RE_1RE1RG_0LB0RF_1RA---_0LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LG_1LE0LF_0RB0LF_1LA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RG_1RE0RF_0LB0RF_1RA0RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0RG1LB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_1RF1LB_0LG1RB_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_14 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0LA_0RE0LG_---0RF_1RG1RF_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0RA_0LE0RG_---0LF_1LG1LF_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_15 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LF_1RE---_1RB1RC_1LE0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RF_1LE---_1LB1LC_1RE0RG_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_16 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD0RA_1LG1LE_0RE0LF_1LA---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0RD0LA_1RG1RE_0LE0RF_1RA---_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_17 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RG1LD_1LE1RD_1RB0LF_1LC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LG1RD_1RE1LD_1LB0RF_1RC1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_18 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE0LE_1RA1LB_1RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE0RE_1LA1RB_1LA1LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_19 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD0RF_1LA1RA_1LB0LD_1RG---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD0LF_1RA1LA_1RB0RD_1LG---_0LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_20 : ~halts (TM_from_str "1RB0LE_1LC0LA_1LF1LD_1LA1RF_1LF1LG_1RD0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RA_1RF1RD_1RA1LF_1RF1RG_1LD0LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_21 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD1RC_1LE0RF_1LB0LG_1LD0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD1LC_1RE0LF_1RB0RG_1RD0RB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_22 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_0RB0LE_1LA1LB_0LD1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LB_0LB0RE_1RA1RB_0RD1RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6312_23 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LE0RD_0RC0LB_0LF1LG_1LF0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_1RE0LD_0LC0RB_0RF1RG_1RF0LG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6312_24 : ~halts (TM_from_str "1RB0LG_1LC0LF_0RD1LC_1LB0RE_1RD1RE_0LA0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0LD1RC_1RB0LE_1LD1LE_0RA0RB_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
