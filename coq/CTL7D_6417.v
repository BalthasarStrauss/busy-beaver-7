(* CTL7D_6417.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6417) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6417_00 : ~halts (TM_from_str "1RB0LG_1LC1RD_---1LA_1RF1LE_0RB0LD_0RA0RD_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_---1RA_1LF1RE_0LB0RD_0LA0LD_0RC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_01 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD---_1LA0LE_1RG0LF_0RD1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD---_1RA0RE_1LG0RF_0LD1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_02 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RG_1LF---_0LC0LE_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LG_1RF---_0RC0RE_1RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_03 : ~halts (TM_from_str "1RB0RB_0LC0LD_---1LA_1RF1LE_0RB0LB_1RG1LE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RD_---1RA_1LF1RE_0LB0RB_1LG1RE_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_04 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LF0LD_1LE0RD_1LC0LG_1LA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RF0RD_1RE0LD_1RC0RG_1RA0LB_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_05 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LD1LB_0RE0RB_0RF---_0RA1RF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0RD1RB_0LE0LB_0LF---_0LA1LF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_06 : ~halts (TM_from_str "1RB0RD_0LC0LD_---1LA_1LF1LE_1RF0LB_0RF1RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RD_---1RA_1RF1RE_1LF0RB_0LF1LG_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_07 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RE1LD_1LA0LG_1RF1RC_0LF1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0LE1RD_1RA0RG_1LF1LC_0RF1RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_08 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD---_1LE1LE_1LG1LF_0LF1RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1LD---_1RE1RE_1RG1RF_0RF1LA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_1LE1LF_1RA1LB_0LB---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA0RD_1RE1RF_1LA1RB_0RB---_0RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_10 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_0RA0RF_1RG0LF_1RE1LB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_0LA0LF_1LG0RF_1LE1RB_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LE1LF_1LA0RA_1LE0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_1RE1RF_1RA0LA_1RE0RG_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_12 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD---_0LD0RA_0RF0LB_0RC0LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD---_0RD0LA_0LF0RB_0LC0RG_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_13 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD---_0LD0RA_0RF0RB_0RC1LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD---_0RD0LA_0LF0LB_0LC1RG_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_14 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD0RB_1RG0LE_1LG1LF_0LC---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD0LB_1LG0RE_1RG1RF_0RC---_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_15 : ~halts (TM_from_str "1RB0RF_0LC0LD_---1LA_1RF1LE_0RB0LB_1RG0LD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_---1RA_1LF1RE_0LB0RB_1LG0RD_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6417_16 : ~halts (TM_from_str "1RB0RF_0RC1LD_1RD---_1RE0RA_1LD1LB_1LG0RD_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_1LD---_1LE0LA_1RD1RB_1RG0LD_0RG1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_17 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD0RA_1LE---_0LA0LC_1LB1RF_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1RD0LA_1RE---_0RA0RC_1RB1LF_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6417_18 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LB1RD_1LE---_0RB0LF_1LF1LA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RB1LD_1RE---_0LB0RF_1RF1RA_1RE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_19 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0LE_1LE0LB_1LA1LF_0LC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0RE_1RE0RB_1RA1RF_0RC0RC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_20 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD1LA_0LE1LF_1RF1RC_0LA---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD1RA_0RE1RF_1LF1LC_0RA---_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_21 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RF_1LD0LE_0LE1RA_1LA---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LF_1RD0RE_0RE1LA_1RA---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_22 : ~halts (TM_from_str "1RB1LA_0LC1RF_---1LD_1LE0RG_0RA1LF_0LG0LB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_---1RD_1RE0LG_0LA1RF_0RG0RB_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_23 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0LC_0LE1LC_0RF---_0RG1LG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD0RC_0RE1RC_0LF---_0LG1RG_1LA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6417_24 : ~halts (TM_from_str "1RB1LB_0RC0RB_1LD1LE_0LD1RB_1LF---_1LG1RD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_1RD1RE_0RD1LB_1RF---_1RG1LD_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
