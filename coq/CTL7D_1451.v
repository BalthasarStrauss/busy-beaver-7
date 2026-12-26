(* CTL7D_1451.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1451) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_00 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0LC_1LE1RA_1LF0LF_1RG0LE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0RC_1RE1LA_1RF0RF_1LG0RE_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_01 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD0RB_1LE1RB_1LF0LE_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD0LB_1RE1LB_1RF0RE_0RA1RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_02 : ~halts (TM_from_str "1RB0LG_1RC0LG_0LD1LG_0RF0RE_1RD---_1LB1RA_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_0RD1RG_0LF0LE_1LD---_1RB1LA_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RG_0RE---_1LF0RF_0LA1LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LG_0LE---_1RF0LF_0RA1RF_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RG_1RE1LA_0LF---_1RC0LD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LG_1LE1RA_0RF---_1LC0RD_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_05 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RA_1LA1LE_1LC1LF_0RD---_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0RD0LA_1RA1RE_1RC1RF_0LD---_0LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_06 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1LD_1LA1LC_---1RF_1RA0RA_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1RD_1RA1RC_---1LF_1LA0LA_0LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_07 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1RC_1LA0LC_1RA1RF_0RA---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1LC_1RA0RC_1LA1LF_0LA---_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_08 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_---1LE_0LA0LA_0RE1LF_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LF_---1RE_0RA0RA_0LE1RF_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1451_09 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0LE_1LC1RF_1LB1LC_0RG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0RE_1RC1LF_1RB1RC_0LG---_0LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_10 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE0LD_1LE---_1RF1LG_1RA1RG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_1RE0RD_1RE---_1LF1RG_1LA1LG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_11 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LD_0RF0RA_0RG1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RD_0LF0LA_0LG1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_12 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LD_0RF1LF_0RG1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RD_0LF1RF_0LG1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_13 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE1LD_0LB1LC_1RF0RD_1RG---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE1RD_0RB1RC_1LF0LD_1LG---_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1451_14 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LA1LD_1LE1RG_0LC0LD_1RA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RA1RD_1RE1LG_0RC0RD_1LA0RD_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_0RG1RD_1LE0LG_1LF0LD_1LB---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_0LG1LD_1RE0RG_1RF0RD_1RB---_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_16 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RC_1RB1LB_0LG1LF_0LA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LC_1LB1RB_0RG1RF_0RA1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_17 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0RG_---1LF_1LG0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD1LD_0RE0LG_---1RF_1RG0RF_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_18 : ~halts (TM_from_str "1RB0RA_1LC0LA_1RE0LD_0LB0LF_1LB0RF_0RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RA_1LE0RD_0RB0RF_1RB0LF_0LC1RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_19 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LB0LA_0LF0RB_0LG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1RB0RA_0RF0LB_0RG0RD_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_20 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA1LD_0LE---_0LF1LG_0LC1LD_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA1RD_0RE---_0RF1RG_0RC1RD_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_21 : ~halts (TM_from_str "1RB0RA_1LC1RE_---0LD_1LE0LF_1RA0LG_1LD1LC_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_---0RD_1RE0RF_1LA0RG_1RD1RC_0LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_22 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RC1LD_0LB1LE_1RA0LC_0RG0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1LC1RD_0RB1RE_1LA0RC_0LG0RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_23 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD0RG_1LB0LE_0LF1RE_---1LC_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RA_1RD0LG_1RB0RE_0RF1LE_---1RC_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1451_24 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD1LF_1LE1RE_0RG1RF_1RD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD1RF_1RE1LE_0LG1LF_1LD0RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
