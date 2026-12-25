(* CTL7D_173.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 173) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LG_0RE1LA_1LE1RA_---1LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD0RG_0LE1RA_1RE1LA_---1RG_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_01 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0RD_1RA0LE_0LC1LC_1RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0LD_1LA0RE_0RC1RC_1LG0LA_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_02 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB1RG_1LE0LD_0RC0LF_0LD0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RB1LG_1RE0RD_0LC0RF_0RD0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_03 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1LD_1LE0LC_1RA0LD_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1RD_1RE0RC_1LA0RD_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_04 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD0LG_0LE0RD_0RA1RF_1LC---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1LD0RG_0RE0LD_0LA1LF_1RC---_1LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_05 : ~halts (TM_from_str "1RB1RF_1RC0RF_0RD---_1LE1LF_1RE0LD_0RA0LG_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_0LD---_1RE1RF_1LE0RD_0LA0RG_0LG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_06 : ~halts (TM_from_str "1RB1RF_1RC0RF_0RD0LD_1LC0LE_1LF---_0RA0LG_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_0LD0RD_1RC0RE_1RF---_0LA0RG_0LG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_07 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD---_0LE1LD_1RA0LE_1RD0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD---_0RE1RD_1LA0RE_1LD0LG_0RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_08 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD---_0RD1LE_1LG1LF_0RA0LD_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD---_0LD1RE_1RG1RF_0LA0RD_1LG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_09 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0LC_0LE1LD_0RA1LB_1RG1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0RC_0RE1RD_0LA1RB_1LG1RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_10 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0LG_1LE---_0LG1LA_1RA1LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1LD0RG_1RE---_0RG1RA_1LA1RG_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_11 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD0RA_1LE0RG_0LE0LF_1LA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_0LD0LA_1RE0LG_0RE0RF_1RA0RB_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_12 : ~halts (TM_from_str "1RB1RF_1RC1LC_1RD0RE_1LE0LG_0RA0LA_0LD---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1LD0LE_1RE0RG_0LA0RA_0RD---_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_13 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD---_1LF0LE_0RC0RA_1RE1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RD---_1RF0RE_0LC0LA_1LE1LG_1RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_14 : ~halts (TM_from_str "1RB1RF_1RC1LF_0RD1RE_1LB1RB_1RD0RA_0LC0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_0LD1LE_1RB1LB_1LD0LA_0RC0LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_15 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD---_0RE0RG_1LF1RD_0LB0LE_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1LD---_0LE0LG_1RF1LD_0RB0RE_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_173_16 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0LB_1LE0LD_0RA0RG_0LB1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0RB_1RE0RD_0LA0LG_0RB1LB_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_173_17 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0LB_1LE0LD_0RA1RG_0LB1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0RB_1RE0RD_0LA1LG_0RB1LB_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_173_18 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0LB_1LE0LD_0RA1RG_0RA1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0RB_1RE0RD_0LA1LG_0LA1LB_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_19 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1LE_1RF0LC_0LD0LA_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1RE_1LF0RC_0RD0RA_0LA1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_173_20 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD---_1LE0LD_1RA0RF_0RE0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_0RD---_1RE0RD_1LA0LF_0LE0RG_1RA1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_21 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0LC_0LE1LD_0RA0LC_1RG0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0RC_0RE1RD_0LA0RC_1LG0RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_22 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0LD_0RG0LE_0LD0LF_1RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0RD_0LG0RE_0RD0RF_1LG0LB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_23 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0LE_1LB---_0LF1LE_1LA0LB_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_0LD0RE_1RB---_0RF1RE_1RA0RB_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_173_24 : ~halts (TM_from_str "1RB1RG_0LC---_1RA0LD_1LE0RG_1LF1LC_1RD0RC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1LA0RD_1RE0LG_1RF1RC_1LD0LC_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
