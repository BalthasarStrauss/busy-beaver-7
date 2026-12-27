(* CTL7D_4550.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4550) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_00 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD0RG_0RE0LF_1LA---_0LA0LB_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD0LG_0LE0RF_1RA---_0RA0RB_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_01 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD1RF_1LE1LA_1RD---_0RG0LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_0LD1LF_1RE1RA_1LD---_0LG0RG_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD---_0LE0RB_1RF1LE_1LG0LB_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD---_0RE0LB_1LF1RE_1RG0RB_0LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_03 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RC0LD_1LA0RB_0RF---_1RD1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0LC0RD_1RA0LB_0LF---_1LD1LG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LD0LB_1LA0LA_0RE1RF_1RC---_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RD0RB_1RA0RA_0LE1LF_1LC---_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD0LC_0LE---_1LA0LE_0RF1RE_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RD0RC_0RE---_1RA0RE_0LF1LE_0RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_06 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RA_1LE---_1RF1LE_0RG1RC_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LA_1RE---_1LF1RE_0LG1LC_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_07 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_0RF1RE_1LB0LE_1LA0RC_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_0LF1LE_1RB0RE_1RA0LC_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_08 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_0RF---_1RC1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_0LF---_1LC1RC_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RA0LD_1RA0LF_1RD1RG_1LC0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0LA0RD_1LA0RF_1LD1LG_1RC0RB_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_10 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD0LA_0LE0RF_0LF1LE_0RB1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD0RA_0RE0LF_0RF1RE_0LB1RA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_11 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE0LC_1LC0LC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE0RC_1RC0RC_0LG0LA_1RE1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4550_12 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RE0LD_1LB1LF_0RA1RE_---1LG_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LE0RD_1RB1RF_0LA1LE_---1RG_1RE1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_13 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LE1RD_---0RB_1RG1LF_0RB1RA_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1RE1LD_---0LB_1LG1RF_0LB1LA_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LC_1RD1RE_1RF0RA_---0LC_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD1RC_1LD1LE_1LF0LA_---0RC_0RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_15 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD0RG_0LA1LF_1LE0LF_1LD---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1LD0LG_0RA1RF_1RE0RF_1RD---_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_16 : ~halts (TM_from_str "1RB0RE_1LB0RC_---0RD_1LE0LG_1LF1RA_1LG0LF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0LC_---0LD_1RE0RG_1RF1LA_1RG0RF_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_17 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1LD_1LB0LD_0RE0RF_1LG0LB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA1RD_1RB0RD_0LE0LF_1RG0RB_0RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB0LF_1LB1RG_0RA1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LB0RF_1RB1LG_0LA1LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_19 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB1LG_1RA---_---0RA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB1RG_1LA---_---0LA_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_20 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LG1LA_0RD1RE_0LA0LC_1LC---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RG1RA_0LD1LE_0RA0RC_1RC---_0LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4550_21 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE0LD_1LC0RF_0RG1RA_1RD1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE0RD_1RC0LF_0LG1LA_1LD1LE_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4550_22 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LF0LD_1LE---_0LC1RB_1RA1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LG_1RF0RD_1RE---_0RC1LB_1LA1RD_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LA0LD_1RA0LE_0RG0LF_0RC1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RA0RD_1LA0RE_0LG0RF_0LC1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4550_24 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RC0RD_0RE---_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_0LC0LD_0LE---_1RF0RB_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
